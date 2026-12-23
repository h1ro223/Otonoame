/* =====================================================================
   音の雨 — 光が降ってくるグランドピアノ
   made by hiro/ヒロ  https://github.com/h1ro223

   1. 設定        色・速さなどの調整はここ
   2. 曲データ    MIDIと楽譜（MusicXML）の読み取り
   3. 音          グランドピアノの音源と残響・自分で弾く時の入力
   4. 映像        WebGL2（音符・煙・火花・鍵盤・光のにじみ）
   5. 画面の操作
   6. 収録曲      （ファイルの一番下）
   ===================================================================== */
'use strict';

/* ============================ 1. 設定 ============================ */
const CONFIG = {
  fallSeconds: 3.0,      // 音符が画面の上から鍵盤まで落ちてくる秒数
  leadIn: 3.4,           // 曲が始まるまでの間（秒）
  tail: 3.5,             // 最後の音のあとの余韻（秒）
  sparks: 1.0,           // 火花の量
  smoke: 1.0,            // 煙の濃さ
  bloom: 1.0,            // 光のにじみ
  reverb: 0.26,          // 残響の量
  hideControlsAfter: 2800 // 操作ボタンが消えるまで（ミリ秒）
};

// right = 右手の色 / left = 左手の色（0〜1のRGB） ui = ボタンの色
const THEMES = {
  moon:   { name: '月白', right: [0.42, 0.62, 1.00], left: [0.52, 0.42, 1.00], ui: '#a9c0ff' },
  aurora: { name: '極光', right: [0.08, 0.95, 0.68], left: [0.22, 0.42, 1.00], ui: '#7cebc9' },
  ember:  { name: '熾火', right: [1.00, 0.46, 0.10], left: [1.00, 0.16, 0.10], ui: '#ffb375' },
  sakura: { name: '夜桜', right: [1.00, 0.38, 0.62], left: [0.62, 0.36, 1.00], ui: '#ffb0cb' },
  prism:  { name: '虹',   right: null, left: null, ui: '#d9d4ff' } // 音の高さで色が変わる
};
const SPEEDS = [0.5, 0.75, 1, 1.25, 1.5];

/* ---- 端末に保存する設定（壊れていても初期値で動く） ---- */
const settings = {
  hq: false,   // 高音質（強弱の段階を増やす）
  edge: false, // 音符の枠を強調
  expr: true,  // 開いた楽譜にペダルと抑揚を補う
  load() {
    try {
      const s = JSON.parse(localStorage.getItem('otonoame'));
      if (s && typeof s === 'object') for (const k of ['hq', 'edge', 'expr']) if (typeof s[k] === 'boolean') this[k] = s[k];
    } catch (e) {}
  },
  save() { try { localStorage.setItem('otonoame', JSON.stringify({ hq: this.hq, edge: this.edge, expr: this.expr })); } catch (e) {} }
};
settings.load();

const $ = id => document.getElementById(id);
const clamp = (x, a, b) => x < a ? a : x > b ? b : x;
const mix = (a, b, t) => a + (b - a) * t;

/* ========================= 2. 曲データ ========================= */
const isBlack = n => [1, 3, 6, 8, 10].includes(n % 12);

/** 標準MIDIファイル → { notes:[{t,end,off,n,v,hand}], duration } */
function parseMidi(buffer) {
  const d = new DataView(buffer), u = new Uint8Array(buffer);
  let p = 0;
  // RIFF形式（.rmi）で包まれている場合にも対応
  for (let i = 0; i < Math.min(64, u.length - 4); i++) {
    if (u[i] === 0x4d && u[i + 1] === 0x54 && u[i + 2] === 0x68 && u[i + 3] === 0x64) { p = i; break; }
    if (i === Math.min(64, u.length - 4) - 1) throw new Error('not midi');
  }
  if (d.getUint32(p) !== 0x4d546864) throw new Error('not midi');
  const headLen = d.getUint32(p + 4), trackCount = d.getUint16(p + 10), division = d.getUint16(p + 12);
  p += 8 + headLen;
  const tempos = [], tracks = [];
  for (let k = 0; k < trackCount && p + 8 <= u.length; k++) {
    const id = d.getUint32(p), len = d.getUint32(p + 4);
    let q = p + 8; const end = Math.min(q + len, u.length);
    p = q + len;
    if (id !== 0x4d54726b) { k--; continue; }
    let tick = 0, status = 0; const ev = [];
    const vlq = () => { let v = 0, b; do { b = u[q++]; v = v * 128 + (b & 127); } while (b & 128 && q < end); return v; };
    while (q < end) {
      tick += vlq();
      let b = u[q];
      if (b & 0x80) { q++; if (b < 0xf0) status = b; } else b = status;
      if (b === 0xff) {
        const type = u[q++], l = vlq();
        if (type === 0x51 && l === 3) tempos.push([tick, (u[q] << 16) | (u[q + 1] << 8) | u[q + 2]]);
        q += l;
      } else if (b === 0xf0 || b === 0xf7) { q += vlq(); }
      else {
        const kind = b & 0xf0, ch = b & 15, a = u[q++];
        const v = (kind === 0xc0 || kind === 0xd0) ? 0 : u[q++];
        if (ch === 9) continue; // ドラムは鳴らさない
        if (kind === 0x90 && v > 0) ev.push([tick, 1, a, v, ch]);
        else if (kind === 0x80 || kind === 0x90) ev.push([tick, 0, a, 0, ch]);
        else if (kind === 0xb0 && a === 64) ev.push([tick, 2, 0, v, ch]);
      }
    }
    tracks.push(ev);
  }
  // 拍 → 秒
  let toSec;
  if (division & 0x8000) {
    const tps = (256 - (division >> 8)) * (division & 255);
    toSec = t => t / tps;
  } else {
    tempos.sort((a, b) => a[0] - b[0]);
    const seg = [[0, 0, 500000]];
    for (const [t, us] of tempos) {
      const l = seg[seg.length - 1];
      seg.push([t, l[1] + (t - l[0]) * l[2] / 1e6 / division, us]);
    }
    toSec = t => {
      let a = 0, b = seg.length - 1;
      while (a < b) { const m = (a + b + 1) >> 1; if (seg[m][0] <= t) a = m; else b = m - 1; }
      return seg[a][1] + (t - seg[a][0]) * seg[a][2] / 1e6 / division;
    };
  }
  // 音符とペダル（ペダルはチャンネルごと）
  const groups = [], pedal = {};
  for (const ev of tracks) {
    const open = {}, byCh = {};
    for (const [tick, kind, n, v, ch] of ev) {
      const t = toSec(tick), key = ch * 128 + n;
      if (kind === 2) (pedal[ch] = pedal[ch] || []).push([t, v >= 64]);
      else if (kind === 1) {
        if (n < 21 || n > 108) continue;
        const note = { t, end: t + 0.1, off: 0, n, v, ch, hand: 1 };
        (open[key] = open[key] || []).push(note);
        (byCh[ch] = byCh[ch] || []).push(note);
      } else if (open[key] && open[key].length) open[key].shift().end = t;
    }
    for (const ch in byCh) groups.push(byCh[ch]);
  }
  return finishSong(groups, pedal);
}

/** 読み取った音を、演奏と映像で使う形に整える（MIDI・楽譜で共通） */
function finishSong(groups, pedal) {
  let notes = groups.flat().sort((a, b) => a.t - b.t || a.n - b.n);
  if (!notes.length) throw new Error('empty');
  // 右手・左手の色分け。パートが分かれていればそれを使い、なければ音の高さで分ける
  const avg = g => g.reduce((s, x) => s + x.n, 0) / g.length;
  const big = groups.filter(g => g.length > 8);
  if (big.length >= 2) {
    const m = big.map(avg), split = (Math.max(...m) + Math.min(...m)) / 2;
    for (const g of groups) { const h = avg(g) >= split ? 1 : 0; for (const x of g) x.hand = h; }
  } else for (const x of notes) x.hand = x.n >= 60 ? 1 : 0;
  // 同じ鍵が同時に2つ書かれている時（声部の重なりなど）は、長い方にまとめる
  const same = {};
  notes = notes.filter(x => {
    const p = same[x.n];
    if (p && x.t - p.t < 0.03) { p.end = Math.max(p.end, x.end); p.v = Math.max(p.v, x.v); return false; }
    same[x.n] = x; return true;
  });
  // 音の強さをそろえる（ファイルによって全体の大きさが違うため）
  const vs = notes.map(x => x.v).sort((a, b) => a - b);
  const k = clamp(92 / vs[Math.floor(vs.length * 0.95)], 0.8, 1.6);
  const shift = notes[0].t;
  const nextSame = {};
  for (const ch in pedal) pedal[ch].sort((a, b) => a[0] - b[0]);
  for (let i = notes.length - 1; i >= 0; i--) {
    const x = notes[i];
    x.v = clamp(x.v * k, 8, 127);
    if (x.end <= x.t) x.end = x.t + 0.05;
    // ペダルを踏んでいる間は、鍵盤を離しても響き続ける
    x.off = x.end;
    const pd = pedal[x.ch];
    if (pd) {
      let a = 0, b = pd.length;
      while (a < b) { const m = (a + b) >> 1; if (pd[m][0] <= x.end) a = m + 1; else b = m; }
      if (a > 0 && pd[a - 1][1]) {
        let j = a; while (j < pd.length && pd[j][1]) j++;
        x.off = j < pd.length ? pd[j][0] : x.end + 6;
      }
    }
    const nx = nextSame[x.n];
    if (nx !== undefined) { x.off = Math.min(x.off, nx); x.end = Math.min(x.end, Math.max(x.t + 0.03, nx - 0.02)); }
    nextSame[x.n] = x.t;
  }
  for (const x of notes) { x.t -= shift; x.end -= shift; x.off -= shift; }
  let duration = 0, lo = 108, hi = 21, longest = 0;
  for (const x of notes) {
    duration = Math.max(duration, x.end); lo = Math.min(lo, x.n); hi = Math.max(hi, x.n); longest = Math.max(longest, x.end - x.t);
  }
  return { notes, duration, lo, hi, longest, pedaled: Object.values(pedal).some(a => a.length > 0) };
}

/* ---- ペダルと抑揚を補う（自分で開いた曲だけ） ----
   読むための楽譜には、ペダルや強弱が書かれていないことが多く、そのまま鳴らすと単調になる。
   もとの値は v0 / off0、補った値は v1 / off1 に入れて、設定でいつでも切り替えられるようにする */
function prepareExpression(song) {
  const notes = song.notes, onsets = [];
  for (const x of notes) {
    x.v0 = x.v1 = x.v; x.off0 = x.off1 = x.off;
    const last = onsets[onsets.length - 1];
    if (last && x.t - last.t < 0.03) last.notes.push(x); else onsets.push({ t: x.t, notes: [x] });
  }
  const added = { pedal: false, touch: false };
  if (!song.pedaled) added.pedal = autoPedal(song, onsets);
  if (isFlatPlaying(onsets, notes)) { autoTouch(notes, onsets); added.touch = true; }
  song.added = added;
}

function useExpression(song) {
  if (!song || !song.added) return;
  for (const x of song.notes) { x.v = settings.expr ? x.v1 : x.v0; x.off = settings.expr ? x.off1 : x.off0; }
}

/** 同時に鳴る音の強さがそろいきっていたら、人の演奏ではなく楽譜そのままのデータ */
function isFlatPlaying(onsets, notes) {
  let chords = 0, same = 0;
  for (const o of onsets) for (const hand of [0, 1]) {
    const g = o.notes.filter(x => x.hand === hand); if (g.length < 2) continue;
    chords++; if (g.every(x => Math.abs(x.v - g[0].v) < 0.5)) same++;
  }
  return chords >= 8 ? same / chords > 0.9 : new Set(notes.map(x => Math.round(x.v))).size <= 6;
}

/** 左手の和音が変わるところで、ペダルを踏みかえる */
function autoPedal(song, onsets) {
  const parts = []; let cur = null;
  for (const o of onsets) {
    const left = o.notes.filter(x => x.hand === 0 || x.n < 55);
    const low = left.length ? Math.min(...left.map(x => x.n)) : null;
    let change = !cur;
    if (cur) {
      const age = o.t - cur.t, all = new Set([...cur.pcs, ...o.notes.map(x => x.n % 12)]);
      const clash = left.some(x => !cur.pcs.has(x.n % 12) && (cur.pcs.has((x.n + 1) % 12) || cur.pcs.has((x.n + 11) % 12)));
      const newBass = low !== null && low < cur.bass && low % 12 !== cur.bass % 12;
      change = age > 2.8 || age > 0.22 && (clash || newBass || all.size > 5);
    }
    if (change) parts.push(cur = { t: o.t, pcs: new Set(), bass: 128, onsets: [] });
    for (const x of o.notes) cur.pcs.add(x.n % 12);
    if (low !== null) cur.bass = Math.min(cur.bass, low);
    cur.onsets.push(o);
  }
  // 歯切れよく切る所（スタッカートなど）では踏まない。そのために、同じ手の次の音までの間を調べる
  const next = [null, null], short = new Set();
  for (let i = onsets.length - 1; i >= 0; i--) {
    for (const x of onsets[i].notes) if (next[x.hand] !== null && x.end - x.t < 0.55 * (next[x.hand] - x.t)) short.add(x);
    for (const x of onsets[i].notes) next[x.hand] = onsets[i].t;
  }
  const sameNext = new Map(), limit = new Map(); // 同じ鍵を弾き直すまでしか響かない
  for (let i = song.notes.length - 1; i >= 0; i--) { const x = song.notes[i]; if (sameNext.has(x.n)) limit.set(x, sameNext.get(x.n)); sameNext.set(x.n, x.t); }
  let used = false;
  parts.forEach((part, i) => {
    const all = part.onsets.flatMap(o => o.notes);
    if (all.filter(x => short.has(x)).length > all.length / 2) return;
    const up = i + 1 < parts.length ? parts[i + 1].t - 0.02 : song.duration + 1.5;
    for (const x of all) {
      const off = Math.min(up, limit.has(x) ? limit.get(x) : Infinity);
      if (off > x.off1 + 0.01) { x.off1 = off; used = true; }
    }
  });
  return used;
}

/** 抑揚：メロディ（右手のいちばん上の音）を前に出し、伴奏は控えめに。フレーズの中ほどをふくらませる */
function autoTouch(notes, onsets) {
  const mean = notes.reduce((s, x) => s + x.v, 0) / notes.length;
  const spread = Math.sqrt(notes.reduce((s, x) => s + (x.v - mean) ** 2, 0) / notes.length);
  const base = spread < 4 ? -13 : 0; // 強弱が何も書かれていない曲は、全体を少しやわらかく
  const melody = [];
  for (const o of onsets) { let top = null; for (const x of o.notes) if (x.hand === 1 && (!top || x.n > top.n)) top = x; if (top) melody.push(top); }
  const avg = melody.reduce((s, x) => s + x.n, 0) / (melody.length || 1);
  const phrases = []; let from = null, end = 0; // 長い休みか、8秒で区切る
  for (const x of melody) {
    if (from === null || x.t - end > 0.4 || x.t - from > 8) phrases.push({ a: x.t, b: x.end });
    from = phrases[phrases.length - 1].a; end = x.end; phrases[phrases.length - 1].b = x.end;
  }
  const lead = new Set(melody); let k = 0;
  for (const o of onsets) {
    while (k + 1 < phrases.length && phrases[k + 1].a <= o.t) k++;
    const f = phrases[k], arc = f ? 7 * Math.sin(Math.PI * clamp((o.t - f.a) / Math.max(0.5, f.b - f.a), 0, 1)) - 3 : 0;
    const bass = Math.min(...o.notes.filter(x => x.hand === 0).map(x => x.n));
    for (const x of o.notes) {
      const d = lead.has(x) ? 8 + clamp((x.n - avg) * 0.35, -7, 8) : x.hand === 1 ? -7 : x.n === bass ? -4 : -12;
      x.v1 = clamp(x.v + base + arc + d, 22, 118);
    }
  }
}

/* ---- 楽譜（MusicXML）の読み取り ---- */
/** 開いたファイルの中身を見て、MIDIか楽譜かを判断する */
async function readSong(buffer) {
  const u = new Uint8Array(buffer), head = String.fromCharCode(...u.subarray(0, 4));
  if (head === '%PDF' || head === '\x89PNG' || u[0] === 0xff && u[1] === 0xd8 || head === 'GIF8' || String.fromCharCode(...u.subarray(4, 8)) === 'ftyp') throw new Error('image');
  if (head.startsWith('PK')) return parseMusicXml(await openMxl(u));
  const text = decodeXml(u);
  if (/^\s*</.test(text)) return parseMusicXml(text);
  return parseMidi(buffer);
}
function decodeXml(u) {
  const code = u[0] === 0xff && u[1] === 0xfe ? 'utf-16le' : u[0] === 0xfe && u[1] === 0xff ? 'utf-16be' : 'utf-8';
  return new TextDecoder(code).decode(u);
}
/** .mxl（zipで圧縮された楽譜）から中の楽譜を取り出す */
async function openMxl(u) {
  const d = new DataView(u.buffer, u.byteOffset, u.byteLength), files = {};
  let e = u.length - 22; while (e >= 0 && d.getUint32(e, true) !== 0x06054b50) e--;
  if (e < 0) throw new Error('bad zip');
  let p = d.getUint32(e + 16, true);
  for (let i = d.getUint16(e + 10, true); i > 0 && d.getUint32(p, true) === 0x02014b50; i--) {
    const nameLen = d.getUint16(p + 28, true), name = new TextDecoder().decode(u.subarray(p + 46, p + 46 + nameLen));
    files[name] = { method: d.getUint16(p + 10, true), size: d.getUint32(p + 20, true), at: d.getUint32(p + 42, true) };
    p += 46 + nameLen + d.getUint16(p + 30, true) + d.getUint16(p + 32, true);
  }
  const open = async f => {
    const from = f.at + 30 + d.getUint16(f.at + 26, true) + d.getUint16(f.at + 28, true), raw = u.subarray(from, from + f.size);
    if (f.method === 0) return decodeXml(raw);
    let unzip; try { unzip = new DecompressionStream('deflate-raw'); } catch (x) { throw new Error('old'); }
    return decodeXml(new Uint8Array(await new Response(new Blob([raw]).stream().pipeThrough(unzip)).arrayBuffer()));
  };
  let name = '';
  if (files['META-INF/container.xml']) { const m = /full-path\s*=\s*["']([^"']+)["']/.exec(await open(files['META-INF/container.xml'])); if (m) name = m[1]; }
  if (!files[name]) name = Object.keys(files).find(n => /\.(musicxml|xml)$/i.test(n) && !n.startsWith('META-INF'));
  if (!name) throw new Error('no score');
  return open(files[name]);
}

const STEP_PC = { C: 0, D: 2, E: 4, F: 5, G: 7, A: 9, B: 11 };
const DYNAMICS = { pppp: 20, ppp: 26, pp: 36, p: 49, mp: 62, mf: 74, f: 88, ff: 102, fff: 114, ffff: 122, fp: 84, sf: 96, sfz: 98, fz: 96, rf: 92, rfz: 92, sfp: 92 };
const BEAT_UNIT = { whole: 4, half: 2, quarter: 1, eighth: 0.5, '16th': 0.25, '32nd': 0.125 };

function parseMusicXml(text) {
  const doc = new DOMParser().parseFromString(text, 'application/xml'), root = doc.documentElement;
  if (doc.querySelector('parsererror') || !/^score-(partwise|timewise)$/.test(root.nodeName)) throw new Error('not score');
  const kids = (el, name) => [...el.children].filter(c => c.nodeName === name);
  const kid = (el, name) => { for (const c of el.children) if (c.nodeName === name) return c; return null; };
  const txt = (el, name) => { const c = el && kid(el, name); return c ? c.textContent.trim() : ''; };
  const num = (el, name, or) => { const v = parseFloat(txt(el, name)); return isFinite(v) ? v : or; };

  // パートごとの小節の一覧
  const parts = root.nodeName === 'score-partwise' ? kids(root, 'part').map(p => kids(p, 'measure')) : [];
  if (root.nodeName === 'score-timewise') {
    const byId = {};
    for (const m of kids(root, 'measure')) for (const p of kids(m, 'part')) (byId[p.getAttribute('id')] = byId[p.getAttribute('id')] || []).push(p);
    parts.push(...Object.values(byId));
  }
  const count = Math.max(0, ...parts.map(p => p.length)); if (!count) throw new Error('empty');
  const bars = Array.from({ length: count }, () => ({ len: 0, notes: [], tempo: [], pedal: [], pause: [], ends: null, times: 0, from: false, back: false, jump: {} }));

  // ---- 1. 楽譜に書かれている順に読む（位置は、小節の頭からの拍数） ----
  const partInfo = parts.map((measures, pi) => {
    let div = 1, shift = 0, fifths = 0; const loud = [], wedges = [], ending = { now: null };
    measures.forEach((m, mi) => {
      const bar = bars[mi]; let at = 0, last = 0, end = 0, grace = [];
      const sound = (el, pos) => {
        const g = k => el.getAttribute(k), tempo = parseFloat(g('tempo')), dyn = parseFloat(g('dynamics'));
        if (tempo > 0) bar.tempo.push([pos, tempo]);
        if (dyn >= 0) loud.push({ mi, pos, staff: 0, v: clamp(dyn * 0.9, 12, 125) });
        for (const k of ['dacapo', 'dalsegno', 'segno', 'coda', 'tocoda', 'fine']) if (g(k)) bar.jump[k] = g(k);
        if (g('damper-pedal')) bar.pedal.push([pos, pi, g('damper-pedal') !== 'no']);
      };
      for (const el of m.children) {
        const kind = el.nodeName;
        if (kind === 'attributes') {
          div = num(el, 'divisions', div);
          const key = kid(el, 'key'), tr = kid(el, 'transpose');
          if (key) fifths = num(key, 'fifths', fifths);
          if (tr) shift = num(tr, 'chromatic', 0) + 12 * num(tr, 'octave-change', 0);
        } else if (kind === 'backup') at = Math.max(0, at - num(el, 'duration', 0) / div);
        else if (kind === 'forward') { at += num(el, 'duration', 0) / div; end = Math.max(end, at); }
        else if (kind === 'sound') sound(el, at);
        else if (kind === 'direction') {
          const pos = Math.max(0, at + num(el, 'offset', 0) / div), staff = num(el, 'staff', 0), snd = kid(el, 'sound');
          for (const type of kids(el, 'direction-type')) for (const x of type.children) {
            if (x.nodeName === 'dynamics' && !(snd && snd.getAttribute('dynamics'))) { const c = x.children[0]; if (c && DYNAMICS[c.nodeName]) loud.push({ mi, pos, staff, v: DYNAMICS[c.nodeName] }); }
            else if (x.nodeName === 'wedge') {
              const t = x.getAttribute('type'), id = x.getAttribute('number') || '1';
              if (t === 'crescendo' || t === 'diminuendo') wedges.push({ id, staff, mi, pos, dir: t === 'crescendo' ? 1 : -1, end: null });
              else if (t === 'stop') { const w = wedges.filter(q => !q.end && q.id === id).pop(); if (w) w.end = { mi, pos }; }
            } else if (x.nodeName === 'pedal') {
              const t = x.getAttribute('type');
              if (t === 'start' || t === 'resume') bar.pedal.push([pos, pi, true]);
              else if (t === 'stop' || t === 'discontinue') bar.pedal.push([pos, pi, false]);
              else if (t === 'change') bar.pedal.push([pos, pi, false], [pos + 0.06, pi, true]);
            } else if (x.nodeName === 'metronome' && !(snd && snd.getAttribute('tempo'))) {
              const unit = BEAT_UNIT[txt(x, 'beat-unit')], per = parseFloat((/[\d.]+/.exec(txt(x, 'per-minute')) || [])[0]);
              if (unit && per > 0) bar.tempo.push([pos, per * unit * (kid(x, 'beat-unit-dot') ? 1.5 : 1)]);
            }
          }
          if (snd) sound(snd, pos);
        } else if (kind === 'barline') {
          const rep = kid(el, 'repeat'), en = kid(el, 'ending');
          if (en && pi === 0) {
            const t = en.getAttribute('type');
            if (t === 'start') ending.now = { nums: (en.getAttribute('number') || '1').split(/[^\d]+/).filter(Boolean).map(Number) };
            if (ending.now) bar.ends = ending.now;
            if (t !== 'start') { bar.endStop = true; ending.stop = true; }
          }
          if (rep && pi === 0) { if (rep.getAttribute('direction') === 'forward') bar.from = true; else { bar.back = true; bar.times = +rep.getAttribute('times') || 0; } }
        } else if (kind === 'note') {
          const dur = num(el, 'duration', 0) / div, isGrace = !!kid(el, 'grace'), chord = !!kid(el, 'chord'), start = chord ? last : at;
          if (!chord && !isGrace) { last = at; at += dur; end = Math.max(end, at); }
          const pitch = kid(el, 'pitch');
          if (!pitch || kid(el, 'cue')) { if (!chord && !isGrace) grace = []; continue; }
          const step = txt(pitch, 'step'), oct = num(pitch, 'octave', 4), n = STEP_PC[step] + 12 * (oct + 1) + Math.round(num(pitch, 'alter', 0)) + shift;
          const x = { at: start, dur, n, pi, staff: num(el, 'staff', 1), voice: txt(el, 'voice'), tie: 0, soft: 0, len: 1, arp: false, orn: '', step, oct, fifths, shift };
          for (const t of kids(el, 'tie')) x.tie |= t.getAttribute('type') === 'start' ? 1 : 2;
          for (const no of kids(el, 'notations')) for (const y of no.children) {
            if (y.nodeName === 'arpeggiate') x.arp = true;
            else if (y.nodeName === 'fermata' && !isGrace) bar.pause.push([start + dur, Math.min(1.2, 0.5 * dur + 0.2)]);
            else if (y.nodeName === 'articulations') for (const z of y.children) {
              if (z.nodeName === 'staccato') x.len = 0.5; else if (z.nodeName === 'staccatissimo' || z.nodeName === 'spiccato') x.len = 0.3;
              else if (z.nodeName === 'accent') x.soft += 12; else if (z.nodeName === 'strong-accent') x.soft += 18;
            } else if (y.nodeName === 'ornaments') for (const z of y.children) {
              if (/^(trill-mark|mordent|inverted-mordent|turn|inverted-turn)$/.test(z.nodeName)) x.orn = z.nodeName;
              else if (z.nodeName === 'tremolo' && (z.getAttribute('type') || 'single') === 'single') x.orn = 'tremolo' + (parseInt(z.textContent, 10) || 3);
            }
          }
          if (isGrace) { x.graceChord = chord; x.soft -= 8; grace.push(x); continue; }
          if (!chord && grace.length) { // 装飾音は、次の音の少し前に入れる
            let k = grace.filter(q => !q.graceChord).length; const g = Math.min(0.13, 0.5 / k); k++;
            for (const q of grace) { if (!q.graceChord) k--; q.at = start - k * g; q.dur = g; bar.notes.push(q); }
            grace = [];
          }
          bar.notes.push(x);
        }
      }
      for (const q of grace) { q.at = Math.max(0, end - 0.13); q.dur = 0.13; bar.notes.push(q); }
      if (pi === 0 && ending.now) { bar.ends = ending.now; if (ending.stop) { ending.now = null; ending.stop = false; } }
      bar.len = Math.max(bar.len, end);
    });
    return { loud, wedges };
  });

  // ---- 2. 強弱（記号と、だんだん強く・弱く） ----
  let sum = 0; for (const b of bars) { b.pos = sum; sum += b.len; }
  partInfo.forEach((info, pi) => {
    const pos = q => bars[q.mi].pos + q.pos, marks = info.loud.map(q => ({ p: pos(q), v: q.v, staff: q.staff })).sort((a, b) => a.p - b.p);
    const levelAt = (p, list) => { let v = 74; for (const m of list) { if (m.p > p + 1e-6) break; v = m.v; } return v; };
    const ramps = info.wedges.filter(w => w.end).map(w => ({ a: pos(w), b: pos(w.end), dir: w.dir })).filter(w => w.b > w.a).sort((x, y) => x.a - y.a);
    for (const w of ramps) {
      w.v0 = levelAt(w.a, marks);
      const next = marks.find(m => m.p > w.a + 1e-6 && m.p <= w.b + 1);
      w.v1 = next && (next.v - w.v0) * w.dir > 0 ? next.v : clamp(w.v0 + 16 * w.dir, 22, 118);
      if (!next) { marks.push({ p: w.b, v: w.v1 }); marks.sort((a, b) => a.p - b.p); }
    }
    for (const b of bars) for (const x of b.notes) if (x.pi === pi) {
      const p = b.pos + x.at, w = ramps.find(q => p >= q.a && p < q.b);
      x.v = (w ? mix(w.v0, w.v1, (p - w.a) / (w.b - w.a)) : levelAt(p, marks)) + x.soft;
    }
  });

  // ---- 3. くり返し・1番かっこ・D.C.・D.S.・Coda を、実際に弾く順に並べる ----
  const order = [], find = k => bars.findIndex(b => b.jump[k]);
  const laterEnding = i => { let j = i; while (j < count && bars[j].ends === bars[i].ends) j++; return j < count && bars[j].ends ? bars[j].ends : null; };
  let i = 0, from = 0, pass = 1, jumped = false;
  while (i < count && order.length < 4000) {
    const b = bars[i];
    if (b.from && from !== i) { from = i; pass = 1; }
    if (b.ends && (jumped ? laterEnding(i) : !b.ends.nums.includes(pass) && laterEnding(i))) { i++; continue; }
    order.push(i);
    if (jumped && b.jump.fine) break;
    if (jumped && b.jump.tocoda && find('coda') > i) { i = find('coda'); continue; }
    if (b.back && !jumped) {
      const more = b.ends ? laterEnding(i) || b.ends.nums.some(q => q > pass) : pass < (b.times || 2);
      if (more) { pass++; i = from; continue; }
    }
    if (b.back || b.endStop && b.ends) { pass = 1; from = i + 1; }
    if (!jumped && (b.jump.dacapo || b.jump.dalsegno)) { jumped = true; i = b.jump.dacapo ? 0 : Math.max(0, find('segno')); continue; }
    i++;
  }

  // ---- 4. 拍 → 秒 ----
  const tempos = [[0, 100]], pauses = [], played = []; let q0 = 0;
  for (const k of order) {
    const b = bars[k], seen = {}; played.push([b, q0]);
    for (const [p, v] of b.tempo.slice().sort((x, y) => x[0] - y[0])) tempos.push([q0 + p, v]);
    for (const [p, v] of b.pause) if (!seen[p.toFixed(3)]) { seen[p.toFixed(3)] = 1; pauses.push([q0 + p, v]); }
    q0 += b.len;
  }
  // 曲の途中に最初のテンポが書かれている時は、頭からその速さにする
  if (tempos.length > 1 && tempos[1][0] < 4) tempos[0][1] = tempos[1][1];
  const seg = [[0, 0, 60 / tempos[0][1]]];
  for (const [p, bpm] of tempos.slice(1)) { const l = seg[seg.length - 1]; seg.push([p, l[1] + (p - l[0]) * l[2], 60 / bpm]); }
  const toSec = p => {
    let a = 0, b = seg.length - 1; while (a < b) { const m = (a + b + 1) >> 1; if (seg[m][0] <= p + 1e-9) a = m; else b = m - 1; }
    let s = seg[a][1] + (p - seg[a][0]) * seg[a][2]; for (const [w, d] of pauses) if (w <= p + 1e-6) s += d; return s;
  };

  // ---- 5. 音符にする（タイはつなげ、装飾記号は細かい音にほどく） ----
  const groups = {}, pedal = {}, open = {};
  const near = (x, d) => { // 調に合わせた、となりの音
    const names = 'CDEFGAB', k = names.indexOf(x.step) + d, st = names[(k + 7) % 7], oct = x.oct + (k > 6 ? 1 : k < 0 ? -1 : 0);
    const s = 'FCGDAEB', alt = x.fifths > 0 ? (s.indexOf(st) < x.fifths ? 1 : 0) : (6 - s.indexOf(st) < -x.fifths ? -1 : 0);
    return STEP_PC[st] + 12 * (oct + 1) + alt + x.shift;
  };
  for (const [b, base] of played) {
    for (const [p, ch, on] of b.pedal) (pedal[ch] = pedal[ch] || []).push([toSec(base + p), on]);
    const roll = {}; for (const x of b.notes) if (x.arp) (roll[x.at] = roll[x.at] || []).push(x.n);
    for (const x of b.notes) {
      if (x.n < 21 || x.n > 108) continue;
      const key = x.pi + '_' + x.n, g = x.pi * 10 + x.staff, a = base + x.at;
      if (x.tie & 2 && open[key] && Math.abs(open[key].q - a) < 0.02) { // 前の音からつながるタイ
        const o = open[key]; o.q = a + x.dur; o.note.end = toSec(o.q); if (!(x.tie & 1)) delete open[key]; continue;
      }
      const put = (p, d, n) => { const t = toSec(p) + (x.arp ? roll[x.at].filter(m => m < x.n).length * 0.045 : 0), note = { t, end: Math.max(t + 0.04, toSec(p + d)), off: 0, n, v: clamp(x.v, 10, 127), ch: x.pi, hand: 1 }; (groups[g] = groups[g] || []).push(note); return note; };
      const up = x.orn && !x.orn.startsWith('tremolo') ? near(x, 1) : 0, down = up ? near(x, -1) : 0, small = Math.min(0.125, x.dur / 4);
      if (x.orn === 'trill-mark' && x.dur >= 0.25) {
        const k = Math.max(3, Math.round(x.dur / 0.125) | 1), w = x.dur / k; for (let j = 0; j < k; j++) put(a + j * w, w, j % 2 ? up : x.n);
      } else if (x.orn === 'mordent' || x.orn === 'inverted-mordent') { // 楽譜の「mordent」は下、「inverted」は上の音
        put(a, small, x.n); put(a + small, small, x.orn === 'mordent' ? down : up); put(a + 2 * small, x.dur - 2 * small, x.n);
      } else if (x.orn === 'turn' || x.orn === 'inverted-turn') {
        const s = x.orn === 'turn' ? [up, x.n, down] : [down, x.n, up]; s.forEach((n, j) => put(a + j * small, small, n)); put(a + 3 * small, Math.max(small, x.dur - 3 * small), x.n);
      } else if (x.orn.startsWith('tremolo') && x.dur) {
        const w = Math.max(0.0625, 1 / Math.pow(2, +x.orn.slice(7))), k = Math.max(1, Math.round(x.dur / w)); for (let j = 0; j < k; j++) put(a + j * w, w * 0.9, x.n);
      } else {
        const note = put(a, x.dur * x.len * 0.98, x.n);
        if (x.tie & 1) { note.end = toSec(a + x.dur); open[key] = { note, q: a + x.dur }; }
      }
    }
  }
  const song = finishSong(Object.values(groups), pedal);
  const work = kid(root, 'work'), who = kid(root, 'identification');
  song.title = txt(work, 'work-title') || txt(root, 'movement-title');
  const c = who && kids(who, 'creator').find(x => x.getAttribute('type') === 'composer'); song.composer = c ? c.textContent.trim() : '';
  return song;
}

function firstIndex(notes, t) { // t 以降で最初に始まる音
  let a = 0, b = notes.length;
  while (a < b) { const m = (a + b) >> 1; if (notes[m].t < t) a = m + 1; else b = m; }
  return a;
}

/* ============================= 3. 音 ============================= */
const IS_TOUCH = matchMedia('(pointer:coarse)').matches;
const IS_PHONE = matchMedia('(pointer:coarse)').matches && Math.min(screen.width, screen.height) < 700;
const SAMPLE_NOTES = [];
for (let n = 21; n <= 108; n += 3) SAMPLE_NOTES.push(n); // 短3度ごとに録音されている
const NOTE_NAMES = ['C', 'C%23', 'D', 'D%23', 'E', 'F', 'F%23', 'G', 'G%23', 'A', 'A%23', 'B'];
// 弱い音から強い音まで16段階で録音されている。数字は、その段階の中心の強さ
const LAYER_VEL = [0, 14, 30, 36, 40, 46, 50, 55, 62, 69, 77, 85, 92, 98, 104, 113, 122];
const LAYERS_ONE = [8], LAYERS_THREE = [8, 4, 12], LAYERS_ALL = [8, 4, 12, 15, 2, 6, 10, 14, 1, 16, 9, 7, 11, 5, 13, 3]; // 読み込む順
const CDNS = ['https://cdn.jsdelivr.net/npm/', 'https://unpkg.com/'];

const audio = {
  ctx: null, master: null, bus: null, buffers: {}, level: {}, voices: new Set(), ready: null, loaded: 0, volume: 0.85, base: false, job: 0,

  layers() { return settings.hq ? (IS_PHONE ? LAYERS_THREE : LAYERS_ALL) : (IS_PHONE ? LAYERS_ONE : LAYERS_THREE); },

  init() {
    if (this.ctx) return;
    try { if (navigator.audioSession) navigator.audioSession.type = 'playback'; } catch (e) {} // iPhoneの消音スイッチ対策
    const AC = window.AudioContext || window.webkitAudioContext;
    const ctx = this.ctx = new AC({ latencyHint: 'interactive' });
    this.bus = ctx.createGain();
    this.master = ctx.createGain(); this.master.gain.value = this.volume;
    const limit = ctx.createDynamicsCompressor();
    limit.threshold.value = -9; limit.knee.value = 9; limit.ratio.value = 6; limit.attack.value = 0.004; limit.release.value = 0.22;
    const dry = ctx.createGain(), wet = ctx.createGain(), hall = ctx.createConvolver();
    dry.gain.value = 1; wet.gain.value = CONFIG.reverb;
    hall.buffer = this.makeHall();
    this.bus.connect(dry).connect(limit);
    this.bus.connect(hall).connect(wet).connect(limit);
    limit.connect(this.master).connect(ctx.destination);
  },

  // ホールの響き（初期反射＋なめらかに減っていく残響）
  makeHall() {
    const ctx = this.ctx, sr = ctx.sampleRate, len = Math.floor(sr * (IS_PHONE ? 2.2 : 3.2));
    const buf = ctx.createBuffer(2, len, sr);
    for (let c = 0; c < 2; c++) {
      const x = buf.getChannelData(c); let lp = 0;
      for (let i = 0; i < len; i++) {
        const t = i / sr, soft = clamp(t / 0.03, 0, 1);
        const a = 0.75 * Math.exp(-t * 7.5); // 高い音ほど早く消える
        lp += ((Math.random() * 2 - 1) - lp) * clamp(0.08 + a * 0.6, 0, 1);
        x[i] = lp * soft * Math.exp(-t * 2.3) * (1 - i / len);
      }
      for (const [ms, g] of [[11, .5], [17, .38], [23, .34], [31, .26], [41, .2]]) {
        const i = Math.floor(sr * (ms + c * 2.7) / 1000); x[i] += g * (c ? -1 : 1);
      }
    }
    return buf;
  },

  load(onProgress) {
    if (this.ready) return this.ready;
    this.loaded = 0;
    // 最初の1組で演奏を始め、残りは裏で読み込む（スマホはメモリ節約のため、ふだんは1組だけ）
    this.ready = this.loadLayer(8, () => { this.loaded++; onProgress(this.loaded / SAMPLE_NOTES.length); });
    this.ready.then(() => { this.base = true; this.syncLayers(); }).catch(() => { this.ready = null; });
    return this.ready;
  },

  async loadLayer(layer, done, alive) {
    const queue = SAMPLE_NOTES.filter(n => !this.buffers[layer + '_' + n]).sort((a, b) => Math.abs(a - 62) - Math.abs(b - 62));
    const worker = async () => {
      while (queue.length && (!alive || alive())) {
        const n = queue.shift(), buf = await this.fetchSample(layer, n);
        if (alive && !alive()) return;
        this.buffers[layer + '_' + n] = buf; this.level[layer + '_' + n] = this.loudness(buf);
        if (done) done();
      }
    };
    await Promise.all(Array.from({ length: 6 }, worker));
  },

  loudness(buf) { // 鳴り始めの大きさ（dB）
    const x = buf.getChannelData(0), a = Math.min(500, x.length >> 1), b = Math.min(a + buf.sampleRate / 2, x.length); let s = 0;
    for (let i = a; i < b; i++) s += x[i] * x[i];
    return 10 * Math.log10(s / (b - a) + 1e-9);
  },

  // 設定（高音質）に合わせて、足りない音を裏で読み込み、使わない音はメモリから消す
  async syncLayers() {
    const job = ++this.job, want = this.layers(), alive = () => job === this.job;
    if (!this.base) { ui.quality(settings.hq ? '曲を開いた時に読み込みます' : ''); return; }
    for (const k in this.buffers) if (!want.includes(parseInt(k, 10))) delete this.buffers[k];
    const total = want.length * SAMPLE_NOTES.length;
    const show = () => { if (alive() && settings.hq) ui.quality(`読み込み中 ${Math.floor(Object.keys(this.buffers).length / total * 100)}%`); };
    show();
    try {
      for (const l of want) { await this.loadLayer(l, show, alive); if (!alive()) return; }
      ui.quality(settings.hq ? '準備できました' : '');
    } catch (e) { if (alive()) { this.job++; ui.quality(settings.hq ? '一部の音を読み込めませんでした。通信を確認して、入れ直してください' : ''); } }
  },

  async fetchSample(layer, n) {
    const file = `@audio-samples/piano-mp3-velocity${layer}@1.0.5/audio/${NOTE_NAMES[n % 12]}${Math.floor(n / 12) - 1}v${layer}.mp3`;
    let err;
    for (const base of CDNS) {
      try {
        const r = await fetch(base + file);
        if (!r.ok) throw new Error(r.status);
        const raw = await r.arrayBuffer();
        const full = await new Promise((ok, ng) => this.ctx.decodeAudioData(raw, ok, ng));
        return this.trim(full, !LAYERS_THREE.includes(layer));
      } catch (e) { err = e; }
    }
    throw err;
  },

  // 先頭の無音を切ってタイミングをそろえ、長すぎる余韻は自然に消してメモリを節約する
  trim(buf, tight) {
    const sr = buf.sampleRate, a = buf.getChannelData(0), max = sr * (IS_PHONE ? 8 : 12);
    let s = 0; while (s < sr * 0.05 && Math.abs(a[s]) < 0.004) s++;
    s = Math.max(0, s - Math.floor(sr * 0.001));
    let last = buf.length; // 高音質で増やす分は、聞こえない余韻も切る
    if (tight) { while (last > s + sr && Math.abs(a[last - 1]) < 0.00025) last--; }
    const len = Math.min(last - s, max), fade = Math.floor(sr * 1.5), cut = buf.length - s > max;
    const out = this.ctx.createBuffer(buf.numberOfChannels, len, sr);
    for (let c = 0; c < buf.numberOfChannels; c++) {
      const x = out.getChannelData(c); x.set(buf.getChannelData(c).subarray(s, s + len));
      if (cut) for (let i = 0; i < fade; i++) x[len - 1 - i] *= i / fade;
    }
    return out;
  },

  play(n, vel, when, dur) {
    const sn = 21 + Math.round((n - 21) / 3) * 3, set = this.layers();
    let id = 0, want = 0, have = 0; // 強さがいちばん近い録音を選ぶ（まだ読み込めていなければ、ある中から）
    for (const l of set) {
      const far = Math.abs(LAYER_VEL[l] - vel);
      if (!want || far < Math.abs(LAYER_VEL[want] - vel)) want = l;
      if (this.buffers[l + '_' + sn]) { have++; if (!id || far < Math.abs(LAYER_VEL[id] - vel)) id = l; }
    }
    if (!id) return null;
    const buf = this.buffers[id + '_' + sn];
    const ctx = this.ctx, src = ctx.createBufferSource(), g = ctx.createGain();
    src.buffer = buf; src.playbackRate.value = Math.pow(2, (n - sn) / 12);
    // 高音質では、段階が変わっても音量が飛ばないように録音の大きさをそろえる
    const db = settings.hq ? 0.185 * (vel - 62) + this.level['8_' + sn] - this.level[id + '_' + sn] : 0.22 * (vel - LAYER_VEL[id]);
    const gain = 1.15 * Math.pow(10, db / 20);
    g.gain.setValueAtTime(gain, when);
    let tail = src;
    if (set.length === 1 || have === 1 && want !== id) { // 録音が1組の時は、弱い音ほど柔らかくして補う
      const f = ctx.createBiquadFilter(); f.type = 'lowpass'; f.Q.value = 0.2;
      f.frequency.value = clamp(900 * Math.pow(2, vel / 26) + n * 20, 1200, 19000);
      src.connect(f); tail = f;
    }
    tail.connect(g).connect(this.bus);
    // 弦を止めるダンパー。低い音ほどゆっくり止まり、最高音域は止まらない
    const damp = n >= 90 ? 1.2 : mix(0.16, 0.07, (n - 21) / 69), off = when + dur;
    src.start(when);
    if (dur < 1e4) { g.gain.setTargetAtTime(0, off, damp); src.stop(off + damp * 8); } // 押している間ずっと鳴る音は、離した時に release で止める
    const voice = { src, g, when, off, vel, damp };
    this.voices.add(voice);
    src.onended = () => { this.voices.delete(voice); g.disconnect(); };
    const max = IS_PHONE ? 72 : 128;
    if (this.voices.size > max) {
      let worst = null, score = 1e9;
      for (const v of this.voices) { const s = v.vel - (ctx.currentTime - v.when) * 14; if (s < score) { score = s; worst = v; } }
      if (worst) this.kill(worst, 0.03);
    }
    return voice;
  },
  release(v, at) { // 鍵盤から指を離した時
    if (!v || !this.voices.has(v)) return;
    const t = Math.max(this.ctx.currentTime, at || 0);
    try { v.g.gain.setTargetAtTime(0, t, v.damp); v.src.stop(t + v.damp * 8); } catch (e) {}
  },
  kill(v, tc) {
    const t = this.ctx.currentTime;
    this.voices.delete(v);
    try { v.g.gain.cancelScheduledValues(t); if (v.when > t) v.g.gain.value = 0; else v.g.gain.setTargetAtTime(0, t, tc); v.src.stop(t + tc * 6); } catch (e) {}
  },
  silence() { for (const v of [...this.voices]) this.kill(v, 0.05); },
  setVolume(x) { this.volume = x * x; if (this.ctx) this.master.gain.setTargetAtTime(this.volume, this.ctx.currentTime, 0.02); }
};

/* ---- 演奏の進行 ---- */
const player = {
  song: null, meta: null, sounding: false, demo: true, rate: 1,
  baseSong: 0, baseClock: 0, cursor: 0, timer: 0,
  prac: { on: false, hand: 2, a: null, b: null }, steps: [], step: 0, // 練習：hand 2=両手 1=右手 0=左手、a〜b=くり返す区間

  clock() { return this.demo ? performance.now() / 1000 : audio.ctx.currentTime; },
  time() {
    if (!this.sounding && !this.demo) return this.baseSong;
    return Math.min(this.baseSong + (this.clock() - this.baseClock) * this.rate, this.gate());
  },
  // 画面用の時刻（スピーカーから音が出るまでの遅れを差し引いて、光と音を合わせる）
  viewTime() {
    if (this.demo || !this.sounding || this.prac.on) return this.time();
    const late = clamp((audio.ctx.outputLatency || audio.ctx.baseLatency || 0), 0, 0.35);
    return this.time() - late * this.rate;
  },
  setSong(song, meta, demo) {
    if (audio.ctx) audio.silence();
    this.song = song; this.meta = meta; this.demo = demo;
    this.prac.a = this.prac.b = null; this.buildSteps();
    this.seek(-CONFIG.leadIn);
  },
  seek(t) {
    if (audio.ctx && !this.demo) audio.silence();
    this.baseSong = t; this.baseClock = this.clock();
    this.cursor = firstIndex(this.song.notes, t); this.resetSteps(t);
    view.resetNotes();
  },
  setRate(r) { this.baseSong = this.time(); this.baseClock = this.clock(); this.rate = r; if (!this.demo) { audio.silence(); this.cursor = firstIndex(this.song.notes, this.baseSong); } },
  start() {
    this.baseClock = this.clock(); this.sounding = true;
    this.cursor = firstIndex(this.song.notes, this.baseSong);
    clearInterval(this.timer); this.timer = setInterval(() => this.schedule(), 40); this.schedule();
  },
  stop() {
    this.baseSong = this.time(); this.sounding = false;
    clearInterval(this.timer); audio.silence();
  },
  schedule() {
    if (!this.sounding || audio.ctx.state !== 'running') return;
    const ahead = document.hidden ? 2.5 : 0.22, now = this.time(), notes = this.song.notes;
    if (this.prac.on && this.prac.b !== null && now >= this.prac.b) { this.seek(this.loopStart()); return; }
    const until = Math.min(now + ahead * this.rate, this.gate());
    while (this.cursor < notes.length && notes[this.cursor].t < until) {
      const x = notes[this.cursor++];
      if (x.mine || x.out) continue; // 練習で自分が弾く音・区間の外の音は鳴らさない
      const when = this.baseClock + (x.t - this.baseSong) / this.rate;
      if (when < audio.ctx.currentTime - 0.12) continue;
      audio.play(x.n, x.v, Math.max(when, audio.ctx.currentTime), (x.off - x.t) / this.rate);
    }
    if (now > this.song.duration + CONFIG.tail) ui.songFinished();
  },

  /* ---- 練習：正しい鍵を押すまで、曲がその場で待つ ---- */
  loopStart() { return (this.prac.a || 0) - 1; },
  gate() { // ここから先へは、正しい音を弾くまで進まない
    if (!this.prac.on || this.demo || this.step >= this.steps.length) return Infinity;
    return this.steps[this.step].t - 0.002;
  },
  buildSteps() { // ほぼ同時に弾く音を1つのまとまりにする
    const P = this.prac, on = P.on && !this.demo, a = P.a === null ? -1 : P.a - 0.005, b = P.b === null ? Infinity : P.b;
    this.steps = [];
    for (const x of this.song.notes) {
      x.out = on && (x.t < a || x.t >= b);
      x.mine = on && !x.out && (P.hand === 2 || x.hand === P.hand);
      x.hit = false;
      if (!x.mine) continue;
      const last = this.steps[this.steps.length - 1];
      if (last && x.t - last.t < 0.05) last.notes.push(x); else this.steps.push({ t: x.t, notes: [x] });
    }
  },
  resetSteps(t) {
    for (const s of this.steps) for (const x of s.notes) x.hit = false;
    let i = 0; while (i < this.steps.length && this.steps[i].t < t) i++;
    this.step = i;
  },
  setPractice(change) {
    const t = this.time(); Object.assign(this.prac, change); this.buildSteps(); this.seek(t);
  },
  waiting() { // いま待っている音（まだ弾いていない分）
    if (!this.prac.on || !this.sounding || this.step >= this.steps.length || this.time() < this.gate() - 0.001) return null;
    return this.steps[this.step].notes.filter(x => !x.hit);
  },
  /** 弾いた音を判定する。正解ならその音符、間違いなら false、判定しない時は null。
      loose：パソコンのキーは数が足りないので、オクターブ違いでも正解にする。
      'far'（MIDIキーボード）は、61鍵で届かない音（ド2〜ド7の外）だけ、オクターブ違いを認める */
  judge(n, loose) {
    if (!this.prac.on || !this.sounding) return null;
    const now = this.time();
    const cur = this.steps[this.step]; // 少し早めに押しても正解にする。ただし順番は飛ばせない
    if (!cur || cur.t > now + 0.3 * this.rate) return false;
    const left = cur.notes.filter(x => !x.hit);
    let hit = left.find(x => x.n === n);
    const far = x => x.n < 36 || x.n > 96;
    if (!hit && loose) hit = left.filter(x => (x.n - n) % 12 === 0 && (loose !== 'far' || far(x))).sort((a, b) => Math.abs(a.n - n) - Math.abs(b.n - n))[0];
    if (!hit) return false;
    for (const x of left) {
      if (x.n === hit.n) x.hit = true;
      else if (loose === 'far' && far(x) && (x.n - hit.n) % 12 === 0) { // 届かない側の音も一緒に鳴らして、弾いたことにする
        x.hit = true; audio.play(x.n, x.v, audio.ctx.currentTime, (x.off - x.t) / this.rate);
      }
    }
    if (cur.notes.every(x => x.hit)) { this.step++; this.baseSong = now; this.baseClock = this.clock(); this.schedule(); }
    return hit;
  }
};

/* ---- 自分で弾く時の入力（画面の鍵盤・パソコンのキー・MIDIキーボード） ---- */
const KEY_ROWS = [ // 下の段は低いド、上の段は1オクターブ上のドから
  ['KeyZ', 'KeyS', 'KeyX', 'KeyD', 'KeyC', 'KeyV', 'KeyG', 'KeyB', 'KeyH', 'KeyN', 'KeyJ', 'KeyM', 'Comma', 'KeyL', 'Period', 'Semicolon', 'Slash'],
  ['KeyQ', 'Digit2', 'KeyW', 'Digit3', 'KeyE', 'KeyR', 'Digit5', 'KeyT', 'Digit6', 'KeyY', 'Digit7', 'KeyU', 'KeyI', 'Digit9', 'KeyO', 'Digit0', 'KeyP']
];
const KEY_NOTE = {}; KEY_ROWS.forEach((row, r) => row.forEach((code, i) => { KEY_NOTE[code] = r * 12 + i; }));
const keyLabel = i => { const c = i < 12 ? KEY_ROWS[0][i] : KEY_ROWS[1][i - 12]; return c ? c.replace(/Key|Digit/, '') : ''; };

const input = {
  keys: new Map(), from: new Map(), waitingPedal: [], trails: [], sustain: false, base: 48, onKeys: false, midi: null,

  /** src = 押した指やキーの目印。同じ目印で離す */
  press(src, n, vel, loose) {
    if (!body.classList.contains('playing') || !audio.base || n < 21 || n > 108) return;
    if (audio.ctx.state !== 'running') audio.ctx.resume();
    this.release(src);
    const got = player.judge(n, loose); if (got) n = got.n;
    const now = audio.ctx.currentTime, old = this.keys.get(n);
    if (old) audio.release(old.voice);
    this.waitingPedal = this.waitingPedal.filter(k => k.n !== n || void audio.release(k.voice));
    const key = { n, v: vel, t: view.time, hand: got ? got.hand : n >= 60 ? 1 : 0, wrong: got === false, voice: audio.play(n, vel, now, Infinity),
      ring: got ? now + (got.off - got.t) / player.rate : 0 }; // 練習では、すぐ離しても曲の長さまでは響かせる
    this.keys.set(n, key); this.from.set(src, key);
    if (ui.mode === 'free') { key.trail = { n, hand: key.hand, t0: view.time, t1: null }; this.trails.push(key.trail); }
    if (!key.wrong) view.strike(n, vel, key.hand);
  },
  release(src) {
    const key = this.from.get(src); if (!key) return;
    this.from.delete(src);
    if (this.keys.get(key.n) === key) this.keys.delete(key.n);
    if (key.trail) key.trail.t1 = view.time;
    if (this.sustain) this.waitingPedal.push(key); else audio.release(key.voice, key.ring);
  },
  pedal(on) {
    this.sustain = on; $('pedal').setAttribute('aria-pressed', on);
    if (!on) { for (const k of this.waitingPedal) audio.release(k.voice, k.ring); this.waitingPedal = []; }
  },
  clear() { for (const s of [...this.from.keys()]) this.release(s); this.pedal(false); this.trails = []; },
  shift(d) { // オクターブ移動
    const next = clamp(this.base + d * 12, 24, view.maxBase || 72);
    if (next === this.base) return;
    for (const s of [...this.from.keys()]) this.release(s);
    this.base = next; view.resize(true);
  },

  init() {
    const c = $('stage');
    const at = e => { // 触った場所の鍵と強さ（手前ほど強い）
      const k = view.keyAt(e.clientX, e.clientY); if (!k) return null;
      // 練習中に鍵が細い時は、近くの正解の鍵に合わせる
      const wait = view.w / view.css < 26 && player.waiting();
      if (wait) { let best = 20; for (const x of wait) { const far = Math.abs(view.kx[x.n] / view.css - e.clientX); if (far < best) { best = far; k.n = x.n; } } }
      return k;
    };
    c.addEventListener('pointerdown', e => {
      const k = body.classList.contains('playing') && e.button === 0 ? at(e) : null;
      this.onKeys = !!k; if (!k) return;
      e.preventDefault(); body.classList.add('nolabels');
      try { c.setPointerCapture(e.pointerId); } catch (x) {}
      this.press('p' + e.pointerId, k.n, k.vel);
      const key = this.from.get('p' + e.pointerId); if (key) { key.x = e.clientX; key.y = e.clientY; }
    });
    c.addEventListener('pointermove', e => { // 指をすべらせると、となりの鍵へ移る
      const key = this.from.get('p' + e.pointerId); if (!key) return;
      const k = view.keyAt(e.clientX, e.clientY);
      const before = view.keyAt(key.x, key.y);
      if (k && (!before || k.n !== before.n)) this.press('p' + e.pointerId, k.n, k.vel);
      const cur = this.from.get('p' + e.pointerId); if (cur) { cur.x = e.clientX; cur.y = e.clientY; }
    });
    for (const t of ['pointerup', 'pointercancel', 'lostpointercapture']) c.addEventListener(t, e => this.release('p' + e.pointerId));
    addEventListener('keyup', e => { this.release(e.code); if (e.code === 'Space' && ui.mode === 'free') this.pedal(false); });
    addEventListener('blur', () => { for (const s of [...this.from.keys()]) this.release(s); if (this.sustain) this.pedal(false); });
  },
  /** パソコンのキー。鍵盤として使ったら true */
  key(e) {
    if (!(e.code in KEY_NOTE)) return false;
    e.preventDefault(); if (e.repeat) return true;
    body.classList.remove('nolabels');
    this.press(e.code, this.base + KEY_NOTE[e.code], 78, true);
    return true;
  },
  // 許可の確認が出るので、「自由に弾く」か「練習」を選んだ時に初めてつなぐ。iPhoneのSafariは非対応
  async connectMidi() {
    if (this.midi || !navigator.requestMIDIAccess) return;
    try {
      const m = this.midi = await navigator.requestMIDIAccess();
      const hook = () => { for (const port of m.inputs.values()) if (!port.onmidimessage) {
        port.onmidimessage = e => this.midiMessage(e.data, port.id); ui.toast(`MIDIキーボードをつなぎました：${port.name || '名前なし'}`);
      } };
      hook(); m.onstatechange = e => {
        if (e.port.type !== 'input') return;
        if (e.port.state === 'connected') hook();
        else { e.port.onmidimessage = null; for (const s of [...this.from.keys()]) if (s.startsWith('m' + e.port.id)) this.release(s); }
      };
    } catch (e) { this.midi = null; }
  },
  midiMessage(d, port) {
    const kind = d[0] & 0xf0, src = 'm' + port + '_' + d[1];
    if (kind === 0x90 && d[2] > 0) { body.classList.add('nolabels'); this.press(src, d[1], d[2], 'far'); }
    else if (kind === 0x80 || kind === 0x90) this.release(src);
    else if (kind === 0xb0 && d[1] === 64 && body.classList.contains('playing')) this.pedal(d[2] >= 64);
  }
};

/* ============================ 4. 映像 ============================ */
const GLSL_HEAD = `#version 300 es
precision highp float; precision highp int; precision highp sampler2D;
`;
const VS_FULL = GLSL_HEAD + `out vec2 uv; void main(){ vec2 p=vec2((gl_VertexID<<1)&2,gl_VertexID&2); uv=p; gl_Position=vec4(p*2.-1.,0.,1.); }`;

const SHADERS = {
  /* --- 煙：小さな流体シミュレーション --- */
  advect: `in vec2 uv; out vec4 o; uniform sampler2D uVel,uSrc; uniform vec2 uTexel; uniform float uDt,uFade;
    void main(){ vec2 c=uv-uDt*texture(uVel,uv).xy*uTexel; o=texture(uSrc,c)*uFade; }`,
  curl: `in vec2 uv; out vec4 o; uniform sampler2D uVel; uniform vec2 uTexel;
    void main(){ float l=texture(uVel,uv-vec2(uTexel.x,0)).y,r=texture(uVel,uv+vec2(uTexel.x,0)).y,b=texture(uVel,uv-vec2(0,uTexel.y)).x,t=texture(uVel,uv+vec2(0,uTexel.y)).x; o=vec4(.5*(r-l-t+b),0,0,1); }`,
  vorticity: `in vec2 uv; out vec4 o; uniform sampler2D uVel,uCurl; uniform vec2 uTexel; uniform float uDt,uTime;
    void main(){ float l=texture(uCurl,uv-vec2(uTexel.x,0)).x,r=texture(uCurl,uv+vec2(uTexel.x,0)).x,b=texture(uCurl,uv-vec2(0,uTexel.y)).x,t=texture(uCurl,uv+vec2(0,uTexel.y)).x,c=texture(uCurl,uv).x;
    vec2 f=.5*vec2(abs(t)-abs(b),abs(r)-abs(l)); f=f/(length(f)+1e-4)*c*22.; f.y*=-1.;
    vec2 v=texture(uVel,uv).xy; v+=f*uDt; o=vec4(clamp(v,-900.,900.),0,1); }`,
  divergence: `in vec2 uv; out vec4 o; uniform sampler2D uVel; uniform vec2 uTexel;
    void main(){ float l=texture(uVel,uv-vec2(uTexel.x,0)).x,r=texture(uVel,uv+vec2(uTexel.x,0)).x,b=texture(uVel,uv-vec2(0,uTexel.y)).y,t=texture(uVel,uv+vec2(0,uTexel.y)).y;
    if(uv.y-uTexel.y<0.) b=-texture(uVel,uv).y; o=vec4(.5*(r-l+t-b),0,0,1); }`,
  pressure: `in vec2 uv; out vec4 o; uniform sampler2D uP,uDiv; uniform vec2 uTexel;
    void main(){ float l=texture(uP,uv-vec2(uTexel.x,0)).x,r=texture(uP,uv+vec2(uTexel.x,0)).x,b=texture(uP,uv-vec2(0,uTexel.y)).x,t=texture(uP,uv+vec2(0,uTexel.y)).x; o=vec4((l+r+b+t-texture(uDiv,uv).x)*.25,0,0,1); }`,
  gradient: `in vec2 uv; out vec4 o; uniform sampler2D uP,uVel; uniform vec2 uTexel;
    void main(){ float l=texture(uP,uv-vec2(uTexel.x,0)).x,r=texture(uP,uv+vec2(uTexel.x,0)).x,b=texture(uP,uv-vec2(0,uTexel.y)).x,t=texture(uP,uv+vec2(0,uTexel.y)).x; o=vec4(texture(uVel,uv).xy-.5*vec2(r-l,t-b),0,1); }`,

  /* --- 背景 --- */
  back: `in vec2 uv; out vec4 o; uniform sampler2D uDye,uLight; uniform vec2 uRes; uniform float uTop,uSmoke; uniform vec3 uTint;
    void main(){ float y=(1.-uv.y)*uRes.y; if(y>uTop){o=vec4(0,0,0,1);return;}
    float h=y/uTop; vec3 c=mix(vec3(.0012,.0014,.0024),vec3(.0035,.0038,.006),h*h);
    c+=uTint*.006*h*h*h;
    vec3 s=texture(uDye,vec2(uv.x,1.-h)).rgb; c+=s*uSmoke;
    float up=(uTop-y)/uTop;
    c+=texture(uLight,vec2(uv.x,.25)).rgb*.12*exp(-up*7.);
    c+=texture(uLight,vec2(uv.x,.75)).rgb*.05*exp(-up*3.2);
    o=vec4(c,1); }`,

  /* --- 鍵盤 --- */
  keys: `in vec2 uv; out vec4 o; uniform sampler2D uKeys,uLight,uRefl; uniform vec2 uRes; uniform float uTop,uKbH,uStrip,uW,uCount,uPx; uniform vec3 uTint;
    float rbox(vec2 p,vec2 b,float r){ vec2 q=abs(p)-b+r; return length(max(q,0.))+min(max(q.x,q.y),0.)-r; }
    vec3 mirror(float x,float dy,float lod){ vec2 u=vec2(x/uRes.x,1.-(uTop-dy)/uRes.y); return textureLod(uRefl,u,0.).rgb; }
    void main(){
      vec2 p=vec2(uv.x*uRes.x,(1.-uv.y)*uRes.y-uTop); if(p.y<0.) discard;
      vec3 near=texture(uLight,vec2(uv.x,.25)).rgb, wide=texture(uLight,vec2(uv.x,.75)).rgb;
      vec3 c; float ky=p.y-uStrip;
      if(ky<0.){ // 黒塗りの板と赤いフェルト
        float t=p.y/uStrip; vec3 r=mirror(p.x,p.y*2.2,0.);
        c=vec3(.004)+r*.34*(1.-t*.5)+near*.05;
        c+=(near*.9+wide*.25+vec3(.03))*exp(-p.y/(1.1*uPx));
        float felt=smoothstep(.66,.74,t); vec3 fc=vec3(.16,.012,.018)*(.16+dot(near,vec3(.5))+dot(wide,vec3(.35)))+vec3(.1,.01,.012)*near;
        c=mix(c,fc*(1.-.55*smoothstep(.8,1.,t)),felt);
      } else if(ky<uKbH){
        float w=uW, i=floor(p.x/w), fx=p.x-(i+.5)*w; i=clamp(i,0.,uCount-1.);
        vec4 K=texelFetch(uKeys,ivec2(int(i),0),0);
        vec4 KL=texelFetch(uKeys,ivec2(max(int(i)-1,0),0),0), KR=texelFetch(uKeys,ivec2(min(int(i)+1,int(uCount)-1),0),0);
        float lip=uKbH*.055, L=uKbH-lip-uPx*1.5+K.a*uKbH*.014, gap=max(w*.022,.55*uPx), rad=min(w*.13,4.*uPx);
        // ---- 白鍵 ----
        float sd=rbox(vec2(fx,ky-L*.5+20.*uPx),vec2(w*.5-gap,L*.5+20.*uPx),rad);
        float a=smoothstep(.6,-.6,sd), v=ky/uKbH;
        float amb=mix(.016,.098,smoothstep(0.,.42,v))*mix(1.,.72,smoothstep(.6,1.,v));
        amb*=.62+.38*sin((uv.x*1.0+.12)*3.14159);
        vec3 ivory=vec3(1.,.965,.905)+.014*sin(i*12.9);
        float ed=smoothstep(0.,2.4*uPx,-sd);
        vec3 lit=near*(1.15*exp(-v*3.6)+.07*exp(-v*1.1))+wide*(.40*exp(-v*2.1)+.035);
        lit+=K.rgb*(.95*exp(-v*2.3)+.16)*K.a;
        vec3 wc=ivory*(vec3(amb)*vec3(.93,.97,1.06)+lit);
        wc*=mix(.72,1.,ed);
        wc+=ivory*(amb*.55+dot(lit,vec3(.12)))*smoothstep(1.6*uPx,.4*uPx,abs(fx+w*.5-gap-1.2*uPx))*.4;       // 左のふちの反射
        float dl=K.a*(1.-KL.a), dr=K.a*(1.-KR.a);                                                     // 沈んだ鍵に落ちる両隣の影
        wc*=1.-.55*dl*smoothstep(w*.26,0.,fx+w*.5)-.38*dr*smoothstep(w*.2,0.,w*.5-fx);
        wc*=1.+.35*smoothstep(3.5*uPx,0.,abs(ky-(L-2.*uPx)))*(1.-K.a*.6);                              // 手前の角のハイライト
        float fl=rbox(vec2(fx,ky-L-lip*.5),vec2(w*.5-gap,lip*.5+2.*uPx),1.5*uPx);
        vec3 front=ivory*(vec3(.026)+wide*.09+K.rgb*K.a*.10)*mix(1.,.35,smoothstep(0.,lip,ky-L));
        c=mix(vec3(.0025),front,smoothstep(.6,-.6,fl)*step(L-rad,ky));
        c=mix(c,wc,a);
        // ---- 黒鍵 ----
        for(int k=0;k<2;k++){
          int b=int(i)+k; if(b>int(uCount)) continue;
          vec4 G=texelFetch(uKeys,ivec2(b,2),0); if(G.x<.5) continue;
          vec4 B=texelFetch(uKeys,ivec2(b,1),0);
          float cx=(float(b)+G.y)*w, hw=G.z*w*.5, bl=uKbH*.635, x=p.x-cx, pr=B.a;
          float sh=rbox(vec2(x-w*.10*(1.-pr*.55),ky-bl*.5-uKbH*(.022-.012*pr)+20.*uPx),vec2(hw,bl*.5+20.*uPx),w*.1);
          c*=mix(1.,.24,smoothstep(w*.20,-w*.10,sh)*(1.-.25*pr));
          float bd=rbox(vec2(x,ky-bl*.5+20.*uPx),vec2(hw,bl*.5+20.*uPx),w*.07);
          float ba=smoothstep(.6,-.6,bd); if(ba<=0.) continue;
          float ft=bl-uKbH*(.075-.018*pr), top=rbox(vec2(x,ky-ft*.5+20.*uPx),vec2(hw*(.74+.05*pr),ft*.5+20.*uPx),w*.09);
          float ta=smoothstep(.9,-.9,top), xn=x/hw, yn=ky/bl;
          vec3 refl=mirror(p.x+xn*w*.25,ky*1.5+uStrip,0.);
          float shade=smoothstep(0.,.35,yn);
          // 側面：となりの白鍵の光を拾う
          vec3 side=vec3(.003)*shade+(near*.16*exp(-yn*2.)+wide*.05)*smoothstep(.62,1.,abs(xn));
          side+=vec3(.014)*shade*smoothstep(-.78,-.92,xn);
          // 手前の斜面
          float fs=smoothstep(ft-1.*uPx,ft+2.*uPx,ky); side=mix(side,vec3(.012)*shade+wide*.07+near*.03+B.rgb*pr*.12,fs*(1.-smoothstep(.0,1.,(ky-ft)/(bl-ft))*.75));
          // 上面：つやのある黒
          vec3 tc=vec3(.0022)*(.5+.5*shade)+refl*(.05+.30*exp(-yn*2.2));
          tc+=vec3(.017,.0185,.022)*shade*exp(-pow((xn+.36)/.17,2.))*(.65+.35*yn);
          tc+=vec3(.012)*shade*exp(-pow((xn-.42)/.10,2.));
          tc+=(near*.20*exp(-yn*5.)+B.rgb*pr*(.42*exp(-yn*3.4)+.02));
          tc+=vec3(.045)*smoothstep(2.2*uPx,0.,abs(ky-ft+1.*uPx))*shade*(1.-xn*xn*.8);
          vec3 bc=mix(side,tc,ta);
          c=mix(c,bc,ba);
        }
        c*=smoothstep(-.02,.07,v)*.75+.25;
      } else { // 鍵盤の手前の黒い木
        float y=(ky-uKbH), t=y/max(uRes.y-uTop-uStrip-uKbH,1.);
        c=vec3(.0014)+vec3(.012,.013,.016)*exp(-y/(2.*uPx))+vec3(.0022,.0023,.003)*exp(-pow((t-.35)/.3,2.));
        c+=wide*(.035*exp(-t*2.6))+near*.05*exp(-y/(5.*uPx));
        c*=smoothstep(0.,2.5*uPx,y)*.8+.2;
      }
      o=vec4(c,1); }`,

  /* --- 光のにじみ --- */
  down: `in vec2 uv; out vec4 o; uniform sampler2D uSrc; uniform vec2 uTexel; uniform float uFirst;
    vec3 s(vec2 d){ vec3 c=texture(uSrc,uv+d*uTexel).rgb; if(uFirst>.5){ float l=dot(c,vec3(.33)); c=max(vec3(0.),mix(vec3(l),c,1.75)); c*=smoothstep(.0,.35,l)*.85+.15; c=min(c,vec3(12.)); c/=1.+max(c.r,max(c.g,c.b))*.12; } return c; }
    void main(){ vec3 c=s(vec2(0))*.125; c+=(s(vec2(-2,2))+s(vec2(2,2))+s(vec2(-2,-2))+s(vec2(2,-2)))*.03125; c+=(s(vec2(0,2))+s(vec2(-2,0))+s(vec2(2,0))+s(vec2(0,-2)))*.0625; c+=(s(vec2(-1,1))+s(vec2(1,1))+s(vec2(-1,-1))+s(vec2(1,-1)))*.125; o=vec4(c,1); }`,
  up: `in vec2 uv; out vec4 o; uniform sampler2D uSrc; uniform vec2 uTexel; uniform float uAmt;
    void main(){ vec2 t=uTexel; vec3 c=texture(uSrc,uv).rgb*4.; c+=(texture(uSrc,uv+vec2(t.x,0)).rgb+texture(uSrc,uv-vec2(t.x,0)).rgb+texture(uSrc,uv+vec2(0,t.y)).rgb+texture(uSrc,uv-vec2(0,t.y)).rgb)*2.; c+=texture(uSrc,uv+t).rgb+texture(uSrc,uv-t).rgb+texture(uSrc,uv+vec2(t.x,-t.y)).rgb+texture(uSrc,uv+vec2(-t.x,t.y)).rgb; o=vec4(c/16.*uAmt,1); }`,
  final: `in vec2 uv; out vec4 o; uniform sampler2D uScene,uBloom; uniform float uAmt,uTime; uniform vec2 uRes;
    float h(vec2 p){ return fract(sin(dot(p,vec2(12.9898,78.233))+uTime)*43758.5453); }
    void main(){ vec3 c=texture(uScene,uv).rgb+texture(uBloom,uv).rgb*uAmt;
    vec2 q=uv-.5; c*=1.-dot(q,q)*.55;
    c*=1.18; c=(c*(2.51*c+.03))/(c*(2.43*c+.59)+.14); c=pow(clamp(c,0.,1.),vec3(1./2.2));
    c+=(h(gl_FragCoord.xy)+h(gl_FragCoord.xy+7.)-1.)/255.*1.3; o=vec4(c,1); }`
};

const VS_NOTE = GLSL_HEAD + `layout(location=0) in vec4 aRect; layout(location=1) in vec4 aCol; uniform vec2 uRes; uniform float uPx; out vec2 vP; flat out vec2 vH; flat out vec4 vC; out float vY;
void main(){ vec2 q=vec2(gl_VertexID&1,gl_VertexID>>1)*2.-1.; vec2 h=aRect.zw*.5; float m=26.*uPx; vP=q*(h+m); vH=h; vC=aCol; vec2 p=aRect.xy+h+vP; vY=p.y; gl_Position=vec4(p.x/uRes.x*2.-1.,1.-p.y/uRes.y*2.,0,1); }`;
const FS_NOTE = GLSL_HEAD + `in vec2 vP; flat in vec2 vH; flat in vec4 vC; in float vY; out vec4 o; uniform float uPx,uTop,uEdge;
void main(){ if(vY>uTop) discard; float r=min(min(vH.x,vH.y),5.5*uPx); vec2 q=abs(vP)-vH+r; float d=length(max(q,0.))+min(max(q.x,q.y),0.)-r;
  float a=smoothstep(.7,-.7,d), near=smoothstep(.15,1.,vY/uTop), on=max(vC.a,0.);
  float m=min(vH.x,vH.y), inn=clamp(-d/(m*.75),0.,1.);
  vec3 col=vC.rgb; float lum=dot(col,vec3(.3,.5,.2));
  vec3 white=mix(col,vec3(1.),.34+.56*near*near);
  vec3 body=mix(col*1.25,white*(1.+.30*near),smoothstep(0.,.8,inn)*(.55+.45*near));
  body*=mix(.78,1.15,near)*(1.+on*.7);
  vec3 glow=col*(.80*exp(-max(d,0.)/(3.4*uPx))+.26*exp(-max(d,0.)/(9.*uPx)))*(.55+.75*near)*(1.+on*1.6);
  if(uEdge>.5){ // 枠の強調：中は濃い色、ふちは明るい線。まわりの光の強さは変えない
    float bw=max(2.2*uPx,1.6), rim=smoothstep(bw+.8,bw-.8,-d);
    vec3 fill=col*col*mix(.10,.16,near)*(1.+on*1.5), line=mix(col,vec3(1.),.55)*mix(1.1,1.7,near)*(1.+on*.5);
    body=mix(fill,line,rim);
    glow*=smoothstep(.2*uPx,3.2*uPx,d);
  }
  float edge=smoothstep(26.*uPx,14.*uPx,d);
  o=vec4((body*a+glow*(1.-a)*edge)*(vC.a<0.?.07:1.),a); }`;

const VS_DOT = GLSL_HEAD + `layout(location=0) in vec4 aPos; layout(location=1) in vec4 aCol; uniform vec2 uRes; out vec2 vP; flat out vec4 vC;
void main(){ vec2 q=vec2(gl_VertexID&1,gl_VertexID>>1)*2.-1.; vP=q; vC=aCol; vec2 p=aPos.xy+q*aPos.zw; gl_Position=vec4(p.x/uRes.x*2.-1.,1.-p.y/uRes.y*2.,0,1); }`;
const FS_DOT = GLSL_HEAD + `in vec2 vP; flat in vec4 vC; out vec4 o; void main(){ float d=dot(vP,vP); if(d>1.) discard; float g=exp(-d*vC.a)*(1.-d); o=vec4(vC.rgb*g,0.); }`;

const view = {
  gl: null, W: 0, H: 0, px: 1, scale: 1, top: 0, kbH: 0, strip: 0, lo: 21, hi: 108, whites: 52, w: 0,
  prog: {}, keyState: [], sparks: [], theme: 'moon', time: 0, last: 0, noteIdx: 0, active: [], slow: 0, frames: 0,

  init() {
    const c = $('stage');
    const gl = this.gl = c.getContext('webgl2', { antialias: false, alpha: false, powerPreference: 'high-performance' });
    if (!gl) return false;
    this.canvas = c; this.build();
    c.addEventListener('webglcontextlost', e => { e.preventDefault(); this.lost = true; });
    c.addEventListener('webglcontextrestored', () => { this.lost = false; this.build(); this.resize(true); });
    for (let n = 0; n < 128; n++) this.keyState.push({ press: 0, glow: 0, r: 0, g: 0, b: 0, on: false });
    this.resize(true);
    return true;
  },
  build() {
    const gl = this.gl;
    const hdr = gl.getExtension('EXT_color_buffer_float') || gl.getExtension('EXT_color_buffer_half_float');
    this.fmt = hdr ? [gl.RGBA16F, gl.RGBA, gl.HALF_FLOAT] : [gl.RGBA8, gl.RGBA, gl.UNSIGNED_BYTE];
    this.hdr = !!hdr;
    const make = (vs, fs) => {
      const pr = gl.createProgram();
      for (const [type, src] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) {
        const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s); gl.attachShader(pr, s);
        if (!gl.getShaderParameter(s, gl.COMPILE_STATUS) && !gl.isContextLost()) throw new Error(gl.getShaderInfoLog(s));
      }
      gl.linkProgram(pr);
      const u = {}, n = gl.getProgramParameter(pr, gl.ACTIVE_UNIFORMS) || 0;
      for (let i = 0; i < n; i++) { const a = gl.getActiveUniform(pr, i); u[a.name] = [gl.getUniformLocation(pr, a.name), a.type]; }
      return { pr, u };
    };
    for (const k in SHADERS) this.prog[k] = make(VS_FULL, GLSL_HEAD + SHADERS[k]);
    this.prog.note = make(VS_NOTE, FS_NOTE); this.prog.dot = make(VS_DOT, FS_DOT);
    this.emptyVao = gl.createVertexArray();
    const inst = max => {
      const vao = gl.createVertexArray(), buf = gl.createBuffer(), data = new Float32Array(max * 8);
      gl.bindVertexArray(vao); gl.bindBuffer(gl.ARRAY_BUFFER, buf); gl.bufferData(gl.ARRAY_BUFFER, data.byteLength, gl.DYNAMIC_DRAW);
      for (let i = 0; i < 2; i++) { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, 4, gl.FLOAT, false, 32, i * 16); gl.vertexAttribDivisor(i, 1); }
      gl.bindVertexArray(null); return { vao, buf, data, max, n: 0 };
    };
    this.notesBuf = inst(2400); this.dotsBuf = inst(7000); this.splatBuf = inst(256);
    const tex = (w, h, filter) => {
      const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t);
      for (const p of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, p, filter);
      for (const p of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D, p, gl.CLAMP_TO_EDGE);
      return t;
    };
    this.keysTex = tex(64, 3, gl.NEAREST); this.keysData = new Float32Array(64 * 3 * 4);
    this.lightTex = tex(256, 2, gl.LINEAR); this.lightData = new Float32Array(256 * 2 * 4);
    this.fluid = null; this.targets = null;
  },
  target(w, h) {
    const gl = this.gl, t = gl.createTexture(), f = gl.createFramebuffer();
    gl.bindTexture(gl.TEXTURE_2D, t);
    gl.texImage2D(gl.TEXTURE_2D, 0, this.fmt[0], w, h, 0, this.fmt[1], this.fmt[2], null);
    for (const p of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, p, gl.LINEAR);
    for (const p of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D, p, gl.CLAMP_TO_EDGE);
    gl.bindFramebuffer(gl.FRAMEBUFFER, f);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0);
    gl.clearColor(0, 0, 0, 1); gl.clear(gl.COLOR_BUFFER_BIT);
    return { t, f, w, h };
  },
  free(x) { if (x) { this.gl.deleteTexture(x.t); this.gl.deleteFramebuffer(x.f); } },

  resize(force) {
    const cw = innerWidth, ch = innerHeight, dpr = Math.min(devicePixelRatio || 1, 2);
    const limit = Math.sqrt((IS_PHONE ? 1.9e6 : 3.8e6) / Math.max(1, cw * ch * dpr * dpr));
    const s = dpr * Math.min(1, limit) * this.scale, W = Math.max(2, Math.round(cw * s)), H = Math.max(2, Math.round(ch * s));
    if (!force && W === this.W && H === this.H) return;
    this.W = this.canvas.width = W; this.H = this.canvas.height = H; this.css = s; this.px = s;
    this.layout();
    const old = this.targets;
    if (old) { this.free(old.scene); old.mips.forEach(m => this.free(m)); }
    const mips = []; let w = W, h = H;
    for (let i = 0; i < 6 && Math.min(w, h) > 16; i++) { w = Math.max(1, w >> 1); h = Math.max(1, h >> 1); mips.push(this.target(w, h)); }
    this.targets = { scene: this.target(W, H), mips };
    if (this.hdr && !this.fluid) {
      const a = [IS_PHONE ? 128 : 192, IS_PHONE ? 80 : 108], b = IS_PHONE ? [256, 160] : [448, 252];
      this.fluid = { vel: [this.target(...a), this.target(...a)], p: [this.target(...a), this.target(...a)], div: this.target(...a), curl: this.target(...a), dye: [this.target(...b), this.target(...b)] };
    }
  },
  // 鍵盤の大きさと位置。横が狭い画面では、曲で使う範囲だけを表示して見やすくする
  layout() {
    const cw = this.W / this.css, ch = this.H / this.css, song = player.song;
    this.lo = 21; this.hi = 108;
    const free = ui.mode === 'free', prac = player.prac.on && !player.demo, small = cw < 760 || IS_TOUCH;
    const octaves = cw < 600 ? 2 : cw < 1100 ? 3 : 7; // 自由に弾く時、指で押せる太さになるように範囲をしぼる
    this.partial = free && small && octaves < 7; this.maxBase = this.partial ? 108 - octaves * 12 : 72;
    if (this.partial) { input.base = Math.min(input.base, this.maxBase); this.lo = input.base; this.hi = this.lo + octaves * 12; }
    else if (!free && song && (cw < 760 || prac && small)) {
      let lo = song.lo, hi = song.hi;
      const mine = prac ? song.notes.filter(x => x.mine) : []; // 練習では、自分が弾く範囲だけにして鍵を太くする
      if (mine.length) { lo = 108; hi = 21; for (const x of mine) { lo = Math.min(lo, x.n); hi = Math.max(hi, x.n); } }
      while (lo % 12 !== 0 && lo % 12 !== 5) lo--;
      while (hi % 12 !== 11 && hi % 12 !== 4) hi++;
      this.lo = Math.max(21, lo); this.hi = Math.min(108, hi);
    }
    let k = 0; this.whiteIndex = [];
    for (let n = this.lo; n <= this.hi; n++) { this.whiteIndex[n] = k; if (!isBlack(n)) k++; }
    this.whites = k; this.w = this.W / k;
    const cs = getComputedStyle(document.documentElement), sb = parseFloat(cs.getPropertyValue('--sbpx')) || 0;
    const portrait = cw < 760 && ch > cw, slip = (portrait ? 142 : ch < 480 ? 74 : 92) + sb;
    let kb = this.w / this.css * 6.4;
    kb = clamp(kb, Math.min(this.w / this.css * 8.5, 96, ch * 0.24), ch * (small && (free || prac) ? (ch < 480 ? 0.44 : 0.34) : ch < 480 ? 0.30 : 0.27));
    this.kbH = Math.round(kb * this.css); this.strip = Math.round(Math.max(7, kb * 0.06) * this.css);
    this.top = Math.round(this.H - (slip * this.css) - this.kbH - this.strip);
    const off = { 1: -0.09, 3: 0.09, 6: -0.13, 8: 0, 10: 0.13 }, d = this.keysData; d.fill(0);
    this.kx = []; this.kw = [];
    for (let n = this.lo; n <= this.hi; n++) {
      const i = this.whiteIndex[n];
      if (isBlack(n)) { const o = off[n % 12] || 0, j = (2 * 64 + i) * 4; d[j] = 1; d[j + 1] = o; d[j + 2] = 0.58; this.kx[n] = (i + o) * this.w; this.kw[n] = this.w * 0.58; }
      else { this.kx[n] = (i + 0.5) * this.w; this.kw[n] = this.w * 0.9; }
    }
    ui.placeLabels();
  },
  /** 画面の座標 → 鍵。{ n, vel } か、鍵盤の外なら null */
  keyAt(cx, cy) {
    const x = cx * this.W / innerWidth, y = cy * this.H / innerHeight - this.top - this.strip;
    if (y < -this.strip || y > this.kbH) return null;
    let n = 0;
    if (y < this.kbH * 0.635) for (let k = this.lo; k <= this.hi; k++) if (isBlack(k) && Math.abs(x - this.kx[k]) < this.kw[k] * 0.56) n = k;
    if (!n) { const i = clamp(Math.floor(x / this.w), 0, this.whites - 1); for (let k = this.lo; k <= this.hi; k++) if (!isBlack(k) && this.whiteIndex[k] === i) n = k; }
    const deep = clamp(y / (this.kbH * (isBlack(n) ? 0.635 : 1)), 0, 1);
    return { n, vel: Math.round(mix(52, 100, deep)) };
  },
  /** 鍵を叩いた瞬間の光と火花 */
  strike(n, vel, hand) {
    if (n < this.lo || n > this.hi) return;
    const c = this.color(n, hand, [0, 0, 0]), k = this.keyState[n];
    k.r = c[0]; k.g = c[1]; k.b = c[2]; k.glow = Math.max(k.glow, 0.55 + 0.85 * vel / 127); k.press = Math.max(k.press, 0.45); k.flash = 0.4 + vel / 127;
    this.burst(n, vel, c);
  },
  resetNotes() { this.active = []; for (const k of this.keyState) k.on = false; this.prevT = undefined; },

  color(n, hand, out) {
    const th = THEMES[this.theme];
    if (!th.right) { // 虹：低い音は赤紫、高い音は水色へ
      const h = ((n - 21) / 87 * 0.86 + 0.93) % 1;
      const f = k => { const q = (k + h * 6) % 6; return 1 - clamp(Math.min(q, 4 - q), 0, 1) * 0.88; };
      out[0] = f(5); out[1] = f(3); out[2] = f(1);
      const l = 0.3 * out[0] + 0.55 * out[1] + 0.15 * out[2], g = 0.55 / (l + 0.12); for (let i = 0; i < 3; i++) out[i] = Math.min(1.1, out[i] * clamp(g, 0.75, 1.25));
      return out;
    }
    const a = hand ? th.right : th.left, b = hand ? th.left : th.right, m = hand ? clamp((72 - n) / 60, 0, 0.35) : clamp((n - 48) / 60, 0, 0.35);
    for (let i = 0; i < 3; i++) out[i] = mix(a[i], b[i], m);
    return out;
  },

  /* ---- 火花 ---- */
  burst(n, vel, c) {
    const s = this.css, p = vel / 127, x = this.kx[n], w = this.kw[n], count = Math.round((16 + 70 * p * p) * CONFIG.sparks * (IS_PHONE ? 0.6 : 1));
    for (let i = 0; i < count; i++) {
      const a = (Math.random() - 0.5) * 2.3, sp = (80 + Math.random() * Math.random() * 720 * (0.35 + p)) * s;
      this.spark(x + (Math.random() - 0.5) * w * 0.8, this.top - 1, Math.sin(a) * sp * 0.75, -Math.cos(a) * sp, 0.5 + Math.random() * 1.9, c, 0.6 + Math.pow(Math.random(), 3) * 1.9, 1.8 + p * 3);
    }
  },
  spark(x, y, vx, vy, life, c, size, bright) {
    if (this.sparks.length > (IS_PHONE ? 2200 : 5200)) return;
    const t = Math.random() * 0.45;
    this.sparks.push({ x, y, vx, vy, life, max: life, r: mix(c[0], 1, t), g: mix(c[1], 1, t), b: mix(c[2], 1, t), size, bright, seed: Math.random() * 100 });
  },
  moveSparks(dt) {
    const s = this.css, k = 0.011 / s, t = this.time, buf = this.dotsBuf, d = buf.data; let n = buf.n, w = 0;
    const drag = Math.exp(-dt * 2.6);
    for (const p of this.sparks) {
      p.life -= dt; if (p.life <= 0) continue;
      const q = p.life / p.max;
      // うずを巻く空気の流れに乗せる
      const ax = Math.cos(p.y * k * 1.7 + t * 0.8 + 2 * Math.sin(p.x * k * 0.9 + p.seed * 0.02)), ay = Math.sin(p.x * k * 1.9 - t * 0.6 + 2 * Math.sin(p.y * k + 1.3));
      p.vx = p.vx * drag + ax * 210 * s * dt; p.vy = p.vy * drag + (ay * 150 - 62) * s * dt;
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (p.y > this.top) { p.y = this.top - 1; p.vy = -Math.abs(p.vy) * 0.3; }
      this.sparks[w++] = p;
      if (n < buf.max) {
        const tw = 0.6 + 0.4 * Math.sin(p.seed + t * (9 + p.seed * 0.12)), b = p.bright * Math.min(1, q * 2.2) * tw, r = p.size * s * 2.1 * (0.55 + 0.45 * q), j = n++ * 8;
        d[j] = p.x; d[j + 1] = p.y; d[j + 2] = r; d[j + 3] = r; d[j + 4] = p.r * b; d[j + 5] = p.g * b; d[j + 6] = p.b * b; d[j + 7] = 3.2;
      }
    }
    this.sparks.length = w; buf.n = n;
  },
  dot(x, y, rx, ry, r, g, b, hard) {
    const buf = this.dotsBuf; if (buf.n >= buf.max) return; const j = buf.n++ * 8, d = buf.data;
    d[j] = x; d[j + 1] = y; d[j + 2] = rx; d[j + 3] = ry; d[j + 4] = r; d[j + 5] = g; d[j + 6] = b; d[j + 7] = hard;
  },

  /* ---- 描画の下請け ---- */
  use(name, set) {
    const gl = this.gl, p = this.prog[name]; gl.useProgram(p.pr); let unit = 0;
    for (const k in set) {
      const u = p.u[k]; if (!u) continue; const v = set[k];
      if (u[1] === gl.SAMPLER_2D) { gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, v.t || v); gl.uniform1i(u[0], unit++); }
      else if (u[1] === gl.FLOAT) gl.uniform1f(u[0], v);
      else if (u[1] === gl.FLOAT_VEC2) gl.uniform2f(u[0], v[0], v[1]);
      else gl.uniform3f(u[0], v[0], v[1], v[2]);
    }
  },
  to(t) { const gl = this.gl; gl.bindFramebuffer(gl.FRAMEBUFFER, t ? t.f : null); gl.viewport(0, 0, t ? t.w : this.W, t ? t.h : this.H); },
  full(name, target, set) { this.to(target); this.use(name, set); this.gl.bindVertexArray(this.emptyVao); this.gl.drawArrays(this.gl.TRIANGLES, 0, 3); },
  inst(buf, name, set) {
    if (!buf.n) return; const gl = this.gl; this.use(name, set);
    gl.bindVertexArray(buf.vao); gl.bindBuffer(gl.ARRAY_BUFFER, buf.buf); gl.bufferSubData(gl.ARRAY_BUFFER, 0, buf.data.subarray(0, buf.n * 8));
    gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, buf.n);
  },

  stepFluid(dt) {
    const F = this.fluid, gl = this.gl; if (!F) return;
    const v = F.vel, tx = [1 / v[0].w, 1 / v[0].h], S = this.splatBuf, R = [v[0].w, v[0].h];
    const swap = a => a.reverse();
    this.full('curl', F.curl, { uVel: v[0], uTexel: tx });
    this.full('vorticity', v[1], { uVel: v[0], uCurl: F.curl, uTexel: tx, uDt: dt }); swap(v);
    // 押された鍵から、煙と上向きの風を出す
    const vel = [], dye = [];
    for (let n = this.lo; n <= this.hi; n++) {
      const k = this.keyState[n]; if (k.glow < 0.02 && !k.on || k.guide && !k.on) continue;
      const x = this.kx[n] / this.W, g = k.glow, wob = Math.sin(this.time * 3.1 + n * 1.7) + 0.6 * Math.sin(this.time * 7.3 + n);
      vel.push([x, wob * 260 * g * dt * 6, (k.on ? 60 + g * 420 : g * 60) * dt * 6, 0.016]);
      dye.push([x, k.r, k.g, k.b, g * dt * (k.on ? 1.5 : 0.35)]);
    }
    const splat = (target, list, W, H, isVel) => {
      S.n = 0;
      for (const e of list) {
        if (S.n >= S.max) break; const j = S.n++ * 8, d = S.data;
        d[j] = e[0] * W; d[j + 1] = H * 0.985; d[j + 2] = W * (isVel ? 0.022 : 0.014); d[j + 3] = H * (isVel ? 0.09 : 0.055);
        if (isVel) { d[j + 4] = e[1]; d[j + 5] = e[2]; d[j + 6] = 0; } else { d[j + 4] = e[1] * e[4]; d[j + 5] = e[2] * e[4]; d[j + 6] = e[3] * e[4]; }
        d[j + 7] = 2.5;
      }
      gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE); this.to(target); this.inst(S, 'dot', { uRes: [W, H] }); gl.disable(gl.BLEND);
    };
    splat(v[0], vel, R[0], R[1], true);
    this.full('divergence', F.div, { uVel: v[0], uTexel: tx });
    for (let i = 0; i < 12; i++) { this.full('pressure', F.p[1], { uP: F.p[0], uDiv: F.div, uTexel: tx }); swap(F.p); }
    this.full('gradient', v[1], { uP: F.p[0], uVel: v[0], uTexel: tx }); swap(v);
    this.full('advect', v[1], { uVel: v[0], uSrc: v[0], uTexel: tx, uDt: dt, uFade: Math.exp(-dt * 0.55) }); swap(v);
    splat(F.dye[0], dye, F.dye[0].w, F.dye[0].h, false);
    this.full('advect', F.dye[1], { uVel: v[0], uSrc: F.dye[0], uTexel: tx, uDt: dt, uFade: Math.exp(-dt * 0.8) }); swap(F.dye);
  },

  /* ---- 1コマ ---- */
  frame(now, forcedDt) {
    if (this.lost || !player.song) return;
    const real = (now - this.last) / 1000 || 0.016; this.last = now;
    const dt = forcedDt || clamp(real, 0.001, 0.05); this.time += dt;
    const gl = this.gl, song = player.song, T = player.viewTime(), s = this.css, px = this.px, top = this.top;
    const moving = player.sounding || player.demo, speed = top / CONFIG.fallSeconds, c = [0, 0, 0];
    this.dotsBuf.n = 0;

    // --- 鍵盤を押す・離す ---
    const notes = song.notes;
    if (this.prevT === undefined || T < this.prevT) { this.prevT = T; this.active = notes.filter(x => x.t <= T && x.end > T && !x.mine && !x.out); this.noteIdx = firstIndex(notes, T); }
    const hits = [];
    while (this.noteIdx < notes.length && notes[this.noteIdx].t <= T) { const x = notes[this.noteIdx++]; if (x.n >= this.lo && x.n <= this.hi && !x.mine && !x.out) { this.active.push(x); hits.push(x); } }
    this.prevT = T;
    this.active = this.active.filter(x => x.end > T);
    for (const k of this.keyState) k.on = k.guide = false;
    for (const x of player.waiting() || []) { const k = this.keyState[x.n]; k.guide = true; this.color(x.n, x.hand, c); k.r = c[0]; k.g = c[1]; k.b = c[2]; } // 次に押す鍵をほのかに光らせる
    for (const x of this.active) { const k = this.keyState[x.n]; k.on = moving; this.color(x.n, x.hand, c); k.r = c[0]; k.g = c[1]; k.b = c[2]; k.v = x.v; k.age = T - x.t; }
    for (const [n, h] of input.keys) { // 自分で押している鍵。間違えた音は色をつけない
      const k = this.keyState[n]; k.on = true; this.color(n, h.hand, c); k.v = h.wrong ? 10 : h.v; k.age = this.time - h.t; k.wrong = h.wrong;
      for (const [q, i] of [['r', 0], ['g', 1], ['b', 2]]) k[q] = h.wrong ? 0.32 : c[i];
    }
    for (const x of hits) {
      if (T - x.t > 0.25) continue;
      this.strike(x.n, x.v, x.hand);
    }
    const L = this.lightData; L.fill(0);
    for (let n = this.lo; n <= this.hi; n++) {
      const k = this.keyState[n];
      k.press += ((k.on ? 1 : 0) - k.press) * (1 - Math.exp(-dt * (k.on ? 38 : 20)));
      const hold = k.on ? 0.34 + 0.4 * (k.v / 127) * Math.exp(-k.age * 0.7) : k.guide ? 0.24 + 0.12 * Math.sin(this.time * 5) : 0;
      k.glow += (hold - k.glow) * (1 - Math.exp(-dt * (k.on ? 6.5 : 5.2)));
      k.flash = (k.flash || 0) * Math.exp(-dt * 7);
      const i = this.whiteIndex[n], j = ((isBlack(n) ? 64 : 0) + i) * 4, g = k.glow * 1.25;
      const d = this.keysData; d[j] = k.r * g; d[j + 1] = k.g * g; d[j + 2] = k.b * g; d[j + 3] = k.press;
      if (k.glow > 0.004) {
        const x = this.kx[n] / this.W * 256, a1 = this.w / this.W * 256 * 0.95, a2 = a1 * 5;
        for (let q = 0; q < 256; q++) {
          const e = (q + 0.5 - x), n1 = k.glow * 1.5 / Math.pow(1 + (e / a1) * (e / a1), 1.6), n2 = k.glow * 0.75 / (1 + (e / a2) * (e / a2)) * Math.exp(-Math.abs(e) / 70), z = (256 + q) * 4;
          const wr = mix(k.r, 1, 0.12), wg = mix(k.g, 1, 0.12), wb = mix(k.b, 1, 0.12);
          L[q * 4] += wr * n1; L[q * 4 + 1] += wg * n1; L[q * 4 + 2] += wb * n1; L[z] += k.r * n2; L[z + 1] += k.g * n2; L[z + 2] += k.b * n2;
        }
        // 当たった場所の光
        const wx = this.kw[n], f = k.flash, h = k.glow;
        this.dot(this.kx[n], top, wx * (1.5 + f * 1.6), 7 * s * (1 + f), mix(k.r, 1, .6) * (h * 1.3 + f * 2.2), mix(k.g, 1, .6) * (h * 1.3 + f * 2.2), mix(k.b, 1, .6) * (h * 1.3 + f * 2.2), 4);
        if (f > 0.02) this.dot(this.kx[n], top, wx * (3 + 4 * f), 46 * s * (0.6 + f), k.r * f * .5, k.g * f * .5, k.b * f * .5, 4);
        if (k.on && !(input.keys.has(n) && k.wrong)) {
          const rate = (18 + 44 * k.v / 127) * CONFIG.sparks * dt * (IS_PHONE ? 0.6 : 1) * (0.35 + Math.exp(-k.age * 1.2));
          for (let q = rate; q > Math.random(); q--) { c[0] = k.r; c[1] = k.g; c[2] = k.b; this.spark(this.kx[n] + (Math.random() - .5) * wx, top - 1, (Math.random() - .5) * 70 * s, -(40 + Math.random() * 170) * s, 0.6 + Math.random() * 1.8, c, 0.5 + Math.random() * 0.6, 1.5 + k.v / 90); }
        }
      }
    }
    this.moveSparks(dt);

    gl.disable(gl.BLEND);
    gl.bindTexture(gl.TEXTURE_2D, this.keysTex); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA32F, 64, 3, 0, gl.RGBA, gl.FLOAT, this.keysData);
    gl.bindTexture(gl.TEXTURE_2D, this.lightTex); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA16F, 256, 2, 0, gl.RGBA, gl.FLOAT, L);
    this.stepFluid(Math.min(dt, 0.033));

    // --- 音符 ---
    const B = this.notesBuf, D = B.data; B.n = 0;
    for (let i = firstIndex(notes, T - song.longest - 0.1); i < notes.length; i++) {
      const x = notes[i], y1 = top - (x.t - T) * speed; if (y1 < -30 * s) break;
      if (x.end < T || x.n < this.lo || x.n > this.hi) continue;
      let h = (x.end - x.t) * speed - 2.5 * s; h = Math.max(h, 9 * s);
      if (y1 - h > top || B.n >= B.max) continue;
      const w = Math.max(this.kw[x.n] * (isBlack(x.n) ? 0.98 : 0.86), 3 * s); this.color(x.n, x.hand, c);
      const j = B.n++ * 8; D[j] = this.kx[x.n] - w / 2; D[j + 1] = y1 - h; D[j + 2] = w; D[j + 3] = h; D[j + 4] = c[0]; D[j + 5] = c[1]; D[j + 6] = c[2];
      D[j + 7] = x.out ? -1 : x.t <= T ? 0.35 + 0.65 * Math.exp(-(T - x.t) * 3) : 0;
    }
    // 自由に弾いた音は、鍵盤から上へのぼっていく
    if (input.trails.length) {
      const now2 = this.time; input.trails = input.trails.filter(r => r.t1 === null || (now2 - r.t1) * speed < top + 40 * s);
      for (const r of input.trails) {
        if (B.n >= B.max || r.n < this.lo || r.n > this.hi) continue;
        const y1 = r.t1 === null ? top + 8 * s : top - (now2 - r.t1) * speed, y0 = Math.max(top - (now2 - r.t0) * speed, -60 * s), h = Math.max(y1 - y0, 9 * s);
        const w = Math.max(this.kw[r.n] * (isBlack(r.n) ? 0.98 : 0.86), 3 * s); this.color(r.n, r.hand, c);
        const j = B.n++ * 8; D[j] = this.kx[r.n] - w / 2; D[j + 1] = y1 - h; D[j + 2] = w; D[j + 3] = h; D[j + 4] = c[0]; D[j + 5] = c[1]; D[j + 6] = c[2];
        D[j + 7] = r.t1 === null ? 0.35 + 0.65 * Math.exp(-(now2 - r.t0) * 3) : 0;
      }
    }
    const res = [this.W, this.H], { scene, mips } = this.targets, th = THEMES[this.theme], tint = th.right || [0.5, 0.45, 1];
    this.full('back', scene, { uDye: this.fluid ? this.fluid.dye[0] : this.lightTex, uSmoke: this.fluid ? 1.9 * CONFIG.smoke : 0, uLight: this.lightTex, uRes: res, uTop: top, uTint: tint });
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); this.inst(B, 'note', { uRes: res, uPx: px * clamp(this.w / s / 25, 0.42, 1.2), uTop: top, uEdge: settings.edge ? 1 : 0 });
    gl.blendFunc(gl.ONE, gl.ONE); this.inst(this.dotsBuf, 'dot', { uRes: res });
    gl.disable(gl.BLEND);

    // --- 鍵盤（つやに映り込ませるため、先に音符だけの縮小画像を作る） ---
    const t1 = [1 / this.W, 1 / this.H];
    this.full('down', mips[0], { uSrc: scene, uTexel: t1, uFirst: 1 });
    this.full('down', mips[1], { uSrc: mips[0], uTexel: [1 / mips[0].w, 1 / mips[0].h], uFirst: 0 });
    if (mips[2]) this.full('down', mips[2], { uSrc: mips[1], uTexel: [1 / mips[1].w, 1 / mips[1].h], uFirst: 0 });
    gl.enable(gl.SCISSOR_TEST); gl.scissor(0, 0, this.W, this.H - top);
    this.full('keys', scene, { uKeys: this.keysTex, uLight: this.lightTex, uRefl: mips[2] || mips[1], uRes: res, uTop: top, uKbH: this.kbH, uStrip: this.strip, uW: this.w, uCount: this.whites, uPx: px, uTint: tint });
    // 火花の光は鍵盤の手前にも少しかかる
    gl.disable(gl.SCISSOR_TEST);

    // --- にじみ → 仕上げ ---
    this.full('down', mips[0], { uSrc: scene, uTexel: t1, uFirst: 1 });
    for (let i = 1; i < mips.length; i++) this.full('down', mips[i], { uSrc: mips[i - 1], uTexel: [1 / mips[i - 1].w, 1 / mips[i - 1].h], uFirst: 0 });
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE);
    for (let i = mips.length - 1; i > 0; i--) this.full('up', mips[i - 1], { uSrc: mips[i], uTexel: [1 / mips[i].w, 1 / mips[i].h], uAmt: 0.85 });
    gl.disable(gl.BLEND);
    this.full('final', null, { uScene: scene, uBloom: mips[0], uAmt: 0.17 * CONFIG.bloom, uTime: this.time % 10, uRes: res });

    // 重い端末では、自動で画質を少し下げてなめらかさを優先する
    if (!forcedDt && real < 0.25) {
      this.slow += real > 0.0235 ? 1 : 0;
      if (++this.frames >= 90) { if (this.slow > 50 && this.scale > 0.5) { this.scale *= 0.82; this.resize(); } this.frames = this.slow = 0; }
    }
  }
};

/* ========================= 5. 画面の操作 ========================= */
const body = document.body;
const fmt = s => { s = Math.max(0, Math.floor(s)); return Math.floor(s / 60) + ':' + String(s % 60).padStart(2, '0'); };

const ui = {
  index: -1, mode: 'listen', idle: 0, request: 0, seeking: false, wake: null,

  init() {
    SONGS.forEach((song, i) => {
      const li = document.createElement('li'), b = document.createElement('button');
      b.className = 'song'; b.type = 'button';
      const own = song.composer === 'オリジナル';
      for (const [cls, text] of [['name', song.title], ['by', own ? '' : song.composer], ['len', fmt(song.dur)]]) {
        if (!text) continue; const s = document.createElement('span'); s.className = cls; s.textContent = text; b.append(s);
      }
      b.onclick = () => this.playIndex(i);
      li.append(b); $(own ? 'listOriginal' : 'listClassic').append(li);
    });
    $('openFile').onclick = () => $('file').click();
    $('file').onchange = e => { const f = e.target.files[0]; e.target.value = ''; if (f) this.playFile(f); };
    if (IS_TOUCH) $('file').removeAttribute('accept'); // iPhoneでは、楽譜ファイルが灰色になって選べなくなるのを防ぐ
    $('freePlay').onclick = () => this.freePlay();
    $('practice').onclick = () => this.practice(!player.prac.on);
    for (const b of $('hands').children) b.onclick = () => { player.setPractice({ hand: +b.dataset.hand }); view.resize(true); this.showPractice(); };
    $('loopA').onclick = () => {
      const t = Math.max(0, player.time()), b = player.prac.b;
      player.setPractice({ a: t, b: b !== null && b > t + 0.5 ? b : null }); this.showPractice();
    };
    $('loopB').onclick = () => {
      const t = Math.min(player.time(), player.song.duration + 0.5), a = player.prac.a || 0;
      if (t < a + 0.5) { this.toast('「ここまで」は、くり返しの始まりより後ろで押してください。'); return; }
      player.setPractice({ a, b: t }); this.showPractice();
    };
    $('loopOff').onclick = () => { player.setPractice({ a: null, b: null }); this.showPractice(); };
    $('octDown').onclick = () => input.shift(-1); $('octUp').onclick = () => input.shift(1);
    $('pedal').onclick = () => input.pedal(!input.sustain);
    for (const b of document.querySelectorAll('.openSettings')) b.onclick = () => this.openSettings(true);
    $('closeSettings').onclick = () => this.openSettings(false);
    $('settings').onclick = e => { if (e.target === $('settings')) this.openSettings(false); };
    for (const [id, key] of [['setHq', 'hq'], ['setEdge', 'edge'], ['setExpr', 'expr']]) {
      const b = $(id); b.setAttribute('aria-checked', settings[key]);
      b.onclick = () => { settings[key] = !settings[key]; b.setAttribute('aria-checked', settings[key]); settings.save(); if (key === 'hq') audio.syncLayers(); if (key === 'expr') useExpression(player.song); };
    }
    input.init();
    $('toLibrary').onclick = () => this.library();
    $('play').onclick = () => this.toggle();
    $('prev').onclick = () => player.time() > 4 || this.index < 0 ? this.jump(-1.2) : this.playIndex((this.index + SONGS.length - 1) % SONGS.length);
    $('next').onclick = () => this.playIndex((this.index + 1) % SONGS.length);
    $('speed').onclick = () => {
      const r = SPEEDS[(SPEEDS.indexOf(player.rate) + 1) % SPEEDS.length]; player.setRate(r);
      $('speed').textContent = (r % 1 === 0 ? r.toFixed(1) : r) + '倍';
    };
    $('theme').onclick = () => { const k = Object.keys(THEMES); this.setTheme(k[(k.indexOf(view.theme) + 1) % k.length]); };
    const seek = $('seek');
    seek.oninput = () => { this.seeking = true; this.fill(seek); $('now').textContent = fmt(seek.value / 1000 * player.song.duration); };
    seek.onchange = () => { this.jump(seek.value / 1000 * player.song.duration); this.seeking = false; };
    const vol = $('volume');
    vol.oninput = () => { audio.setVolume(vol.value / 100); this.fill(vol); };
    vol.oninput();
    const root = document.documentElement, canFull = root.requestFullscreen || root.webkitRequestFullscreen;
    if (!canFull) $('full').hidden = true, $('full').style.display = 'none';
    $('full').onclick = () => {
      if (document.fullscreenElement || document.webkitFullscreenElement) (document.exitFullscreen || document.webkitExitFullscreen).call(document);
      else { const p = canFull.call(root); if (p && p.catch) p.catch(() => {}); }
    };
    // 触った時だけ操作ボタンを出す
    const wake = () => this.awake();
    addEventListener('pointermove', wake); addEventListener('pointerdown', wake);
    $('stage').addEventListener('click', () => { if (body.classList.contains('playing') && !this.justWoke && !input.onKeys) this.toggle(); });
    addEventListener('keydown', e => {
      if (e.ctrlKey || e.metaKey || e.altKey) return;
      if ($('settings').classList.contains('show')) { if (e.code === 'Escape') this.openSettings(false); return; }
      if (!body.classList.contains('playing')) return;
      const onButton = e.target.tagName === 'BUTTON', onRange = e.target.type === 'range';
      if (input.key(e)) return;
      if (this.mode === 'free') {
        if (e.code === 'Space') { e.preventDefault(); if (!e.repeat) input.pedal(true); }
        else if (e.code === 'ArrowUp' || e.code === 'ArrowDown') { e.preventDefault(); input.shift(e.code === 'ArrowUp' ? 1 : -1); }
        else if (e.code === 'Escape' && !document.fullscreenElement) this.library();
        return;
      }
      if (e.code === 'Space' && !onButton) { e.preventDefault(); this.toggle(); }
      else if (e.code === 'ArrowRight' && !onRange) this.jump(player.time() + 5);
      else if (e.code === 'ArrowLeft' && !onRange) this.jump(player.time() - 5);
      else if (e.code === 'Escape' && !document.fullscreenElement) this.library();
      this.awake();
    });
    // ファイルを画面に落として再生
    let depth = 0;
    addEventListener('dragenter', e => { e.preventDefault(); depth++; body.classList.add('dropping'); });
    addEventListener('dragleave', () => { if (--depth <= 0) { depth = 0; body.classList.remove('dropping'); } });
    addEventListener('dragover', e => e.preventDefault());
    addEventListener('drop', e => { e.preventDefault(); depth = 0; body.classList.remove('dropping'); const f = e.dataTransfer.files[0]; if (f) this.playFile(f); });
    // 長押しメニュー・拡大・ダブルタップを防ぐ
    addEventListener('contextmenu', e => e.preventDefault());
    addEventListener('dblclick', e => e.preventDefault());
    for (const t of ['gesturestart', 'gesturechange']) document.addEventListener(t, e => e.preventDefault(), { passive: false });
    document.addEventListener('touchmove', e => { if (e.touches.length > 1) e.preventDefault(); }, { passive: false });
    const relayout = () => { this.safeArea(); view.resize(true); };
    addEventListener('resize', relayout); addEventListener('orientationchange', () => setTimeout(relayout, 300));
    document.addEventListener('visibilitychange', () => {
      if (!document.hidden) { view.resetNotes(); if (player.sounding) { if (audio.ctx.state !== 'running') audio.ctx.resume(); this.keepScreenOn(); } }
    });
  },
  safeArea() { // iPhoneの下の余白を、映像側にも伝える
    const p = document.createElement('div'); p.style.cssText = 'position:fixed;height:env(safe-area-inset-bottom,0px)';
    body.append(p); document.documentElement.style.setProperty('--sbpx', p.offsetHeight); p.remove();
  },
  fill(r) { r.style.setProperty('--v', (r.value - r.min) / (r.max - r.min) * 100 + '%'); },
  setTheme(k) { view.theme = k; $('themeName').textContent = THEMES[k].name; document.documentElement.style.setProperty('--light', THEMES[k].ui); },
  awake() {
    if (body.classList.contains('idle')) { // ボタンを出すためのタップでは、一時停止しない
      this.justWoke = true; clearTimeout(this.justTimer); this.justTimer = setTimeout(() => { this.justWoke = false; }, 400);
      body.classList.remove('idle');
    }
    clearTimeout(this.idle);
    this.idle = setTimeout(() => { if (player.sounding && !this.seeking) { body.classList.add('idle'); if (document.activeElement) document.activeElement.blur(); } }, CONFIG.hideControlsAfter);
  },
  toast(msg) { const t = $('toast'); t.textContent = msg; t.classList.add('show'); clearTimeout(this.toastTimer); this.toastTimer = setTimeout(() => t.classList.remove('show'), 5000); },
  async keepScreenOn() { try { if (navigator.wakeLock) this.wake = await navigator.wakeLock.request('screen'); } catch (e) {} },

  playIndex(i) {
    const s = SONGS[i], bin = atob(s.midi), u = new Uint8Array(bin.length);
    for (let k = 0; k < u.length; k++) u[k] = bin.charCodeAt(k);
    this.begin(parseMidi(u.buffer), s, i);
  },
  async playFile(f) {
    // 音はタップした瞬間に準備しておく（iPhone対策）
    audio.init(); audio.ctx.resume();
    let song;
    try { song = await readSong(await f.arrayBuffer()); }
    catch (e) {
      this.toast({
        empty: 'このファイルには、ピアノで弾ける音が入っていませんでした。',
        image: 'PDFや画像の楽譜は読み取れません。MusicXML（.musicxml / .mxl）かMIDI（.mid）を選んでください。',
        old: 'このブラウザでは .mxl を開けません。ブラウザを最新版にするか、.musicxml を選んでください。'
      }[e.message] || 'このファイルは読み込めませんでした。MIDI（.mid）か楽譜（.musicxml / .mxl）を選んでください。');
      return;
    }
    prepareExpression(song); useExpression(song);
    const added = [song.added.pedal && 'ペダル', song.added.touch && '抑揚'].filter(Boolean).join('と');
    if (settings.expr && added) this.toast(`この曲には${added}の指定が足りないので、自動で付けました。「設定」で切れます。`);
    this.begin(song, { title: song.title || f.name.replace(/\.[^.]+$/, ''), composer: song.composer || '', theme: view.theme }, -1);
  },
  async begin(song, meta, index) {
    const id = ++this.request;
    audio.init(); audio.ctx.resume();
    if (!player.demo && player.sounding) player.stop();
    this.index = index; this.mode = 'listen'; body.classList.remove('sounding', 'free'); input.clear();
    player.setSong(song, meta, false); player.sounding = false; this.showPractice();
    this.setTheme(meta.theme); view.resize(true);
    body.classList.add('playing'); this.awake();
    $('total').textContent = fmt(song.duration); $('opening').classList.remove('show');
    if (!await this.prepare(id)) return;
    $('openingTitle').textContent = meta.title; $('openingComposer').textContent = meta.composer === 'オリジナル' ? '' : meta.composer;
    void $('opening').offsetWidth; $('opening').classList.add('show');
    this.resume();
  },
  // ピアノの音を用意する。途中で別の曲が選ばれたり、失敗したら false
  async prepare(id) {
    const box = $('loading'), slow = setTimeout(() => box.classList.add('show'), 250);
    try {
      await audio.load(p => { $('loadingBar').style.transform = `scaleX(${p})`; });
    } catch (e) {
      if (id === this.request) { this.library(); this.toast('ピアノの音を読み込めませんでした。通信を確認して、もう一度曲を選んでください。'); }
      return false;
    } finally { clearTimeout(slow); box.classList.remove('show'); }
    return id === this.request;
  },

  /* ---- 自由に弾く ---- */
  async freePlay() {
    const id = ++this.request;
    audio.init(); audio.ctx.resume(); input.connectMidi();
    this.index = -1; this.mode = 'free'; player.rate = 1; player.prac.on = false; player.sounding = false;
    player.setSong({ notes: [], duration: 0, lo: 48, hi: 84, longest: 0 }, { title: '', composer: '', theme: view.theme }, false);
    input.clear(); input.base = 48; this.showPractice();
    body.classList.remove('sounding', 'idle', 'nolabels'); body.classList.add('playing', 'free'); $('opening').classList.remove('show');
    view.resize(true);
    if (!await this.prepare(id)) return;
    this.toast(IS_TOUCH ? '鍵盤をさわって弾けます。手前をさわるほど強い音になります。' : '鍵盤のクリックか、キーボードの Z〜／ と Q〜P で弾けます。↑↓でオクターブ移動、スペースを押している間は音が伸びます。');
    this.keepScreenOn();
  },
  /* ---- 練習 ---- */
  practice(on) {
    if (on) input.connectMidi();
    player.setPractice({ on, a: null, b: null }); view.resize(true); this.showPractice();
    if (on) { body.classList.remove('nolabels'); this.toast(IS_TOUCH ? '光った鍵を押すと、曲が進みます。' : '光った鍵を押すと、曲が進みます。キーボードで弾く時は、鍵盤に出ている文字を押してください。'); }
  },
  showPractice() {
    const P = player.prac, on = P.on, d = player.song ? player.song.duration : 0, mark = $('loopMark');
    body.classList.toggle('practising', on); $('practice').setAttribute('aria-pressed', on);
    for (const b of $('hands').children) b.setAttribute('aria-pressed', +b.dataset.hand === P.hand);
    const loop = on && d > 0 && P.a !== null; $('loopOff').disabled = !loop; mark.style.display = loop ? 'block' : 'none';
    if (loop) { const b = P.b === null ? d : Math.min(P.b, d); mark.style.left = P.a / d * 100 + '%'; mark.style.width = Math.max(0, b - P.a) / d * 100 + '%'; }
    this.placeLabels();
  },
  // パソコンのどのキーで弾けるかを、鍵盤の上に出す
  placeLabels() {
    const box = $('labels'), free = this.mode === 'free', on = !IS_TOUCH && (free || player.prac.on && !player.demo);
    box.textContent = ''; if (!on) return;
    for (let n = view.lo; n <= view.hi; n++) {
      const text = free ? (n < input.base ? '' : keyLabel(n - input.base)) : keyLabel(n % 12); if (!text) continue;
      const s = document.createElement('span'), black = isBlack(n); s.textContent = text; if (black) s.className = 'b';
      s.style.left = view.kx[n] / view.css + 'px'; s.style.top = (view.top + view.strip + view.kbH * (black ? 0.47 : 0.84)) / view.css + 'px';
      box.append(s);
    }
  },
  /* ---- 設定 ---- */
  openSettings(on) { $('settings').classList.toggle('show', on); if (on) $('closeSettings').focus({ preventScroll: true }); else if (document.activeElement) document.activeElement.blur(); },
  quality(text) { $('hqState').textContent = text; },

  resume() { audio.ctx.resume(); player.start(); body.classList.add('sounding'); $('play').setAttribute('aria-label', '一時停止'); this.keepScreenOn(); this.awake(); },
  pause() { player.stop(); body.classList.remove('sounding'); $('play').setAttribute('aria-label', '再生'); body.classList.remove('idle'); if (this.wake) { this.wake.release().catch(() => {}); this.wake = null; } },
  toggle() {
    if (!player.song || player.demo || this.mode === 'free' || $('loading').classList.contains('show') || !audio.loaded) return;
    if (player.sounding) this.pause(); else { if (player.time() > player.song.duration) player.seek(-1.2); this.resume(); }
  },
  jump(t) {
    const P = player.prac, loop = P.on && P.b !== null;
    player.seek(clamp(t, loop ? player.loopStart() : -1.2, loop ? P.b - 0.05 : player.song.duration)); this.awake();
  },
  songFinished() {
    if (player.prac.on) { this.pause(); player.seek(player.prac.a === null ? -1.2 : player.loopStart()); this.toast('最後まで弾けました！もう一度弾く時は、再生を押してください。'); return; }
    if (this.index >= 0) { // 次の曲へ。最後まで行ったら最初に戻る
      this.playIndex((this.index + 1) % SONGS.length);
    } else { this.pause(); this.library(); }
  },
  library() {
    this.request++; if (player.sounding) this.pause();
    if (audio.ctx) { input.clear(); audio.silence(); }
    this.mode = 'listen'; player.prac.on = false; this.showPractice();
    body.classList.remove('playing', 'sounding', 'idle', 'free'); $('opening').classList.remove('show');
    this.demo();
  },
  demo() { // 曲えらびの後ろで、音なしで静かに流れる
    const s = SONGS.find(x => x.id === 'lake'), bin = atob(s.midi), u = Uint8Array.from(bin, ch => ch.charCodeAt(0));
    player.rate = 1; $('speed').textContent = '1.0倍'; player.sounding = false;
    player.setSong(parseMidi(u.buffer), s, true); player.seek(-1); this.setTheme('moon'); view.resize(true);
  },
  tick() {
    if (!body.classList.contains('playing') || this.seeking || !player.song || this.mode === 'free') return;
    const t = clamp(player.time(), 0, player.song.duration), v = Math.round(t / player.song.duration * 1000), s = $('seek');
    if (+s.value !== v) { s.value = v; this.fill(s); }
    const text = fmt(t); if ($('now').textContent !== text) $('now').textContent = text;
  }
};

/* =========================== 6. 収録曲 ===========================
   midi は .mid ファイルをbase64という文字列にしたもの。
   クラシックの演奏データ：Bernd Krueger (http://www.piano-midi.de) CC BY-SA 3.0 DE（形式を変換して収録）
   ノクターン第2番：Mutopia Project（Renato Biolcati Rinaldi 浄書）の楽譜 CC BY-SA をもとに、強弱・テンポ・ペダルを付けて演奏データにしたもの
   オリジナル曲：Claude 作曲
   ================================================================= */
const SONGS = [
  { id: 'clair', title: '月の光', composer: 'ドビュッシー', theme: 'moon', dur: 247,
    midi: 'TVRoZAAAAAYAAQACAfRNVHJrAAASYocqkE0kAFArjWVNAAxQAABJIQBNJ41RSQAATQAASB8ASyWDCkgAAEsAAEkbAE0ggzBJAABNAABIGQBLHpcaSAAASwAARiIASSiDHkYAAEkAAEgcAEsigxBIAABLAABGGwBJIIUfSQAATS6KF00AAEktiCtGAABJAABEHABIIoMTRAAASAAARhoASR+DIUYAAEkAAEQWAEgbk2dCIYMnRAAASAAARieDHEYAAEgkgxBIAABGJIMYRgAASyeCfEsAAEYlgn9CAAxGAABCHABEKIMFRAAARiWCf0YAAEQkgwNCAAA/HoMSRAAAQiKDBEIAAEQhgndEAABCIYkMPwAMQgAAPx4AQSKJGD8AAD0cgxJBAAxBJoMWQQAAQiWDDUIAAEElgxhBAABGJ4MDRgAAQSWDCD0AAEEAAD8ngwE/AABBJYMIQQAAPyWDCDocgwk/AAA9IoMFPQAAPyKDBj8AAD0iiRE6AAA9AAA4FgA8G4xyOAAAPACDPDUXADgcgwg1AAA4AIQsTSEAUCeKKU0ADFAAAEkdAE0jjVBJAABNAABCGwBGGwBLKoMLSwAATSWDME0AAEsfkzlCAABGAIMySwAAPSEARCcASSeDHj0AAEkAAD8iAEsog0lEAAw/AABLAABEIgBJIgBQKIloSQAMRAAAUAAAQSAASSAATSaJc0EAAEkAgxtNAABCGwBGGwBLKoMLSwAATSWDME0AAEsfiXNLAABJJYl0QgAARgCDJ0kADD0hAEQhAEkngx09AABJAAA/IgBLKINZPwAARAAASwAARigATS0AUjCFOUYAAFIAAEQnAFAuiX1NAAxEAABQAABBJQBNLIgJQQAMTQAAQSAARiAASyiCfEsAAE0lgxtNAABLIYVKSwAASSWKUUYADEkAAEYhiH5BAABGAIUETSUAUiUAWSiIBlIADEskAFIkAFcngnJLAABSAABXAAxLJABSJABXJ4JfSwAAVwAUUgAMTQAAWQAASyYAUiYAVymCflIADEsAAFcAAEklAFIlAFUognJJAABSAABVAAxJJQBSJQBVKIJfSQAAUgAAVQAgSSYAUiYAVSmCflIADEkAAFUAAEgkAE4kAFIkAFQngnJIAABOAABSAABUAAxIJABOJABSJABUJ4JfSAAATgAAUgAAVAAgSCQATiQAUiQAVCeETlIADEgAAE4AAFQAAEkhAFIhAFUkhRpSAAxJAABVAABGIQBOIQBSJIpyRgAATgAAUgCFBE0uAFIuAFkwiAZSAAxOKABSKABaKoJpTQAAUgAAWQAMTgAAWgAATSUAUiUAWSaCaVIADE0AAFkAAEsnAFInAFcoglxLAABSAABXACBNJgBSJgBZJ4JmUgAMTQAAWQAASyYAUiYAVyeCZFIADEsAAFcAAEknAFInAFUogmVJAABSAABVACFLJQBSJQBXJoJyUgAMSwAAVwAASSUAUiUAVSaCXkkAAFIAAFUAIEglAFIlAFQmhCVIAABSAABUAABXKzVXAABJIgBSIgBVJYUaUgAMSQAAVQAARiEATiEAUiOORU4ADEYAAFIAAEIxAE4zhAZCAABOAABELQBLLQBQL4QFRAAASwAAUAAASDEAVDOEFUgAAFQAAEYuAE4uAFIwhBdOAAxGAABSAABCLABOLoQiQgAATgCCbkIkAEgkAEskAE4ngkRCAABIAABLAABOAAxCJABIJABLJABOJ4I4QgAASwAATgACSAAMQicASCcASycATiqCPUIAAEgAAEsAAE4ADEIlAEglAEslAE4ogiZCAABIAABLAABOABtEKABIKABLKABQLIJMSAAASwAMRAAAUAAAQicASCcASycATiqICEIAAEgAAEsAAE4AhBBCKQBJLQBONYN7QgAATgAARDcAUDyDa0kADEQAAFAAAEk3AFU8hAJJAABVAABGLABONABSOYQLTgAMRgAAUgAAQjAATjSEF0IAAE4AgltCJwBGJwBLJwBOKoI5QgAARgAASwAATgAMQicARicASycATiqCMkIAAEsAAE4AAUYADEIqAEYqAEsqAE4ugjlCAABGAABLAABOAAxCKABGKABLKABOLIIlQgAARgAASwAATgAbRCsASCsATSsAUC+CT0QAAEgAAE0AAFAAAEIqAEYqAEsqAE4uh2xCAABGAABLAABOAIQRQjYARjEASTEATj2DekIAAE4AAEQ9AFBGg3VEAABGAABJAABQAABLPgBXR4N6SwAAVwAASTAATjEAUjEAVUGEClIADEkAAFUAAEY5AFJBhBdGAABOAABSAIJbRjAATjAAUjKCOUYAAE4AAFIADEYwAE4wAFIygjJOAABSAAJGAAxGMwBOMwBSNYI5RgAATgAAUgAMRjEATjEAUjOCJEYAAE4AAFIAG0gyAFAyAFQ0gk9IAABQAABUAABGMgBOMgBSNII+RgAATgAAUgAdSTMAUjMAVTWCQVIADEkAAFUAAEs3AFI3AFc5gS1LAABSAABXAIE7UDMvVTgvXEGOAVAAAFUAAFwAgUdQLShVMipcN4ZPUAAAVQAAXACBXVAtLVUyL1w3jXdQAABVAABcAIJXRCBiSyFpUCeJXkQADEsAAFAAAEElAEQojltBAIExRAAMRCQARyeFNkcAAEklgTZEAIFWSQAAQSUARCiOM0EAgTREAAxEJQBHKIUARAAMRwAARCiCQEQAAEEqAEkuhHtBAABJAABEKABLLII7RAAASwAASSwATTCHFEkADE0AAEErAEkvhHJJAAxBAABJLABNMIJMSQAATQAASzEATzWCN0sAAE8AAEkrAE0vgidJAAxNAABGKwBJL4InRgAASQAMQysARicASSqCMkMAAEEkgjJBAAA9IoItPQAMRgAASQAAPSaDTD0AADokg1w6AABGNI1+RgAASDOEW0gAAE04CkQmgRBBJhNEAIEQQQAJTQAVRjSNcEYAAEg4hElIAABNPAlEJoEQQSYTRACBBU5ACkEACU0Ah3lCLoERRi6BEUIAAEYAAE4AAE06gRFCLoERQgAARi6BEUYAAE0AAEo6gRFCLoERQgAARi6BEUYAAEoAAEs8gQ1CMYEMQgAARjGBDUYAAEsAAFJDhTVSAIdrUDOFWlAAgTFNMwBQM4w7TQCBElAADFA5AFM5hDhQAABTAABVPII5VQAATTkAUDmMG00AgRNQAAxQPgBTPoQLUAAMUwAAUEaCAlAAAFVXgwlJM4EDSQAAUEl5TDN4TAAAUAAAVQAAWFaCdkw2fEwAAFVGd1A2dlAAAFUAAFgAAFxagnRQOHxQAABYRnFTOHpcAAxTAABYAABcXIJ0UDh8UAAAVTh7VQAAUTh8UQAAXAAAWluCdE40fE4AAFU0fFUAAFE0fFEAgnRONHxOAABVNHxVAABRNHZaAAxRAABaW4JzTjR7TgAAVTR8VQAAUTR7UQCCck40fE4AAFU0e1UAAFE0fFEAAFoAAF1bg3hdAABhW4EDVTSBBFUAAGEAAE5SgnJCNHxCAABJNHtJAABFNHxFAIJyQjR8QgAASTR7SQAARTR8RQAATgAAUVSDeFEAAEw0AFVPgQlMAABRNH5VAAxRAABVTwBYT4IYVQAAWAAAU0UAV0WCGVMAAFcAAFFFAFVFghNRAABVAABQSgBTSoM5UAAAUwAATkMAUUOFOk4AAFEAAEw8AFA8ghNMAABQAABLPABOPIITSwAATgAAST4ATD6CGkkAAEwAAEc6AEs6ghlHAABLAABFOABJOIIWRQAASQAARDkARzmCK0QAAEcAAEI0AEU0gipCAABFAABAMQBEMYIXOS6CF0AAAEQAAD8rAEIrgiI/AABCAAA9KABAKIIjPQAMOQAAQAAANiUAPSUAPyiFIjYAADgkgkc4AAA6JoRPPQAMOgAAPSWCHT8ADD0AADwlAD8lAEIshEw/AABCAAw/KABCJQBGLIIxPwAMPAAAQgAARgAANiUAPSUAPyiFDDYAADgigj84AAA6JoRMPQAMOgAAPSWCHT8ADD0AADwlAD8lAEIohEw/AABCAAw/JABCJABGJ4IzPAAAPwAAPSKCGD0AAEIAAEYAGkQnAEgnAE0qgiREAABIAABNAABCJgBGJgBLKYIZQgAARgAMSwAAPSQAQiQARieCKz0AADoigiY6AAA9IoIXQgAMPQAARgAAOh8AQiEARCSCJjoAADwigiM8AAA/IoIVQgAMPwAARAAAPSIAQiIARiKCCz0AAEIAAEYAGEQnAEgnAE0qgiJEAABIAABNAABCJgBGJgBLKYIWQgAARgAMSwAAPSQAQiQARieCLT0AADoigiY6AAA9IoIYQgAMPQAARgAAOh8AQiEARCSCLDoAADwigiY8AAA/IoI9PwAAQgAARAAASzCBGz8ggRo/AABCIoEbQgAARiCBG0YAAEIigRZCAAA/IIEWPwCBGT8ggRk/AABCJIEZQgAARiCBGUYAAEIkgRRCAAA/IIEVPwAASwAATjWEcU4AAEgeAFIygSZIAABLIIEZSwAMUgAASzCBHj8ggR0/AABCIoEdQgAARiCBHEYAAEIigRtCAAA/IIEbPwCBIj8ggSI/AABCJIEiQgAARiCBIkYAAEIkgS5CAAA/IIEtPwAASwAATjWFIk4AAEggAFI0gUhIAABLIIFISwAAUgAAVzSDXEskgRxLAABOIYEbTgAAUiCBG1IAg1VLJIEbSwAATiGBG04AAFQggRpUAINVSyGBHUsAAE4ggR1OAABSH4EfUgCDaUsggSBLAABOH4EhTgAAUR+BIFEAAFcAAFU0g3FLH4EmSwAATh6BJk4AAFMcgSZTAABVAABXNIQXSxyBP0sAAE4cgUROAABRG4IPUQAAVwCKG1kmAFwmiipZAAxcAABZJ41IWQAAVCEAVySCflQAAFcAAFUdAFkfgwhVAABZAABUGwBXHZZuVAAAVwAAUiQAVSeCeVIAAFUAAFQeAFchgwVUAABXAABSHABVHoUTVQAMUgAAVSYAWSmKC1UADFkAAFIhAFUkiBFSAABVAABQHABUHoJwUAAAVAAAUhsAVR2Cf1IAAFUAAFAYAFQak2dQAABUAIJ/TiMAUiaCdU4AAFIAAFAgAFQjgn1QAABUAABOHQBSI4MYUgAAVyaCfFcAAFIkgnlOAABSAABNHQBQJ4MBUAAAUiSCdFIAAFAjhXpNAABQAABLHgBOIYJsSwAATgAATR0AUB+Cd00AAFAAAEsdAE4fiRhLAABOAABFIABNIYkZRQCCd00ADEkiAE0lgnpJAABNAABLIQBOJIJ6SwAATgAASR0ATSSDGU0AAFImgwNSAABNJIJ4SQAMTQAASRwASyWCa0sAAE0kgnNNAABLJIMISQCCdksAAEYeAEkhgm5GAABJAABIHQBLH4J5SAAASwAARh0ASR+JOEYAAEkAAEQYAEgajWFEAABIAINYNRoAOBqDIDUAADgAhGtNJABQJIsfTQAMUAAASSEATSGOPkkAAE0AAEIZAEYZAEsngyNLAABNIoNKTQAASx2UUUIAAEYAg05LAAA9JABEJABJJIM3PQAASQAAPyUASyWDZUQADD8AAEsAAEQlAE0lAFAlijZNAAxEAABQAABBIQBJIQBNIYpBQQAASQCDNE0AAEEZAEYZAEsngyNLAABNIoNKTQAASx2KQksAAEkdixRBAABGAABJAINkOCEAPSWDWD0AAD8ohFg4AAA/AAA9IQBBIQBGJYpoPQAAQQAMRgAAOBsAPRsAQR+KczgAAD0AAEEAg2w6IQA9IQBCJYNYQgAARCiEUjoAAD0AAEQAAEIdAEYdAEkhin5CAABGAAxJAAA9GgBCGgBGHYsJPQAAQgAARgCDbDwjAEIjAEYjg1hGAABIJYRGSAAMPAAAQgAARBgASB0ATR2MEkQADEgAAE0AADwVAEIZAEQZjGQ8AABCAABEAIdROBmBWTgAAD0ZgVU9AIUKOBqBTDgAADwagUg8AABBGoFEQQCGRDgcgUY4AAA9GoFDPQCEfjgbgUg4AAA8G4FJPAAAQRuBbEEAAEQeAEchiixEAAxHAABAGwBJHYp0QAAASQCHI0QZgVVEAABJGYFOSQCFC0QagUxEAABIGoFISAAATRqBRE0AhkNEHIFGRAAASRqBREkAhH5EG4FIRAAASBuBSUgAAE0bgWxNAABQHgBTIYo4UwAAVSKKZ1AADFUAAFAeAFMhijhTAABVIopzVQAAWCWLFVAAAFgAAFklAFwoqW1QGIEdVRqBEFkADFkcgRBcAAxcIpw0UAAAVQAAWQAAXAAA/y8ATVRyawAAGfIAsEAAAEB/AJBBJABEK59RsEAAAJBBAABEAABCHgBFJJ08QgAARQAAQSEARCeLDLBAf5MTQAAAkEEAAEQAAD8gAEImgxewQH+GZUAAkzaQPwAAQgAMPR8APyWMVLBAf4YSkD8ADD0AADwcAD8hKrBAAIhRkD8ADDwAADoeAD0hkiU6AAA9AAA5HAA8IYkYOQAAPAAAOBwAOiGKabBAf4d7kDgAADYmJLBAAIhhkDoADDYAADUaADgfiRA4AIkVNQAAMxcANhx/sEB/hEuQMwAALByHKDYAACUeJ7BAAIMVQH8AkCUAACwAgwhBHgBEJJkWsEAAAJBBAABEAAAqHAAxIYMPMQAMMRYANhYAOhYAPRuQIyoAiUUxAAw2AAA6AAA9AAApHgAxJIFMsEB/gWaQNRwAOCGGczUAADgAAD0cAEEhHrBAAIF1QH+HVZA9AABBAAwpAAAxAAA4GwA9IIlzsEAAAJA4AAA9AAAqHAAxIYIjsEB/bJAxAAwxFgA2FgA6FgA9G4ZFsEAAiWmQKgCJdDEAADYAADoAAD0AACwkgVmwQH+BWpA1HAA7IYZqOwAMNQAAOxwAPRwAQSEZsEAAhntAf4ZbkDsAAD0AAEEAhk0sAAAuJz6wQACCXZA1IAA6IAA/KIthPwAAPSV/sEB/hDSQLgCOKDUAADoAAD0AABseACckB7BAAIEZQH+DZJBBIABCIABGIIgGQgAARgAMPx8AQh8ARh8bsEAAaEB/gW+QPwAAQgAARgAMPx8AQh8ARh+CXz8AFEIAAEYADBsAACcAAEEAAD8gAEIgAEYggn5CAABGAAw/AAA9HwBCHwBGHw+wQAB/QH+BZJA9AABCAABGAAw9HwBCHwBGH4JfPQAAQgAARgAgPSIAQiIARiKCfkIAAEYADD0AADwgAEIgAEYgF7BAAIE/QH+BHJA8AABCAABGAAw8IABCIABGIIJfPAAAQgAARgAgPB8AQh8ARh+ETkIAAEYADDwAAD0eAEIeAEYehRo9AABCAABGAAw6HAA9HABCHAywQACBNEB/iTJAAACQOgAAPQAAQgAAGx4AJx4ALiSBK7BAf4NZkEEiAEIiAEYiiAZCAABGAAxCIgBGIgBLIhWwQACBJkB/gS6QQQAAQgAARgAMSwAAQSAAQiAARiCCaUIAAEYADBsAACcAAC4AAEEAAD8hAEIhAEYhEbBAAF5Af4FtkD8AAEIAAEYAIEEgAEIgAEYggmZCAABGAAxBAAA/IABCIABGIIJkQgAARgAMsEAAAJA/AAA9IwBCIwBGIzSwQH+CMZA9AABCAABGACE/IQBCIQBGIYJyQgAARgAMPwAAPSEAQiEARiGCXj0AAEIAAEYAIDwgAEIgAEYgFbBAAExAf4NtkEIAAEYADDwAAD0fAEIfAEYfhRpCAABGAAw9AAA6HgA/HgBCHiWwQACBDkB/iHiQOgAAPwAAQgAAICMALCpOsEAAgRtAf4I9kDYwhAY2AAA4JgA8IQA/J4N5PAAMOAAAPDKECT8ADCAAACwAADwAADonAD8iAEIoFbBAAHdAf4MLkEIADDoAADYshCKwQAAAkDYAAD8AACEjAC0qggSwQH9qkDYeADweAD8egkQ2AAA8AAA/AAw2HgA8HgA/HoI4NgAAPAAAPwAONiEAPCEAPyGCPTYAADwAAD8ADDYfADwfAD8fgiY2AAA8AAA/ABs4IgA8IgA/IoJMPAAAPwAMIQAALQAAOAAANiEAPCEAPyERsEAAgU9Af4YokDYAADwAAD8AACInAC4uH7BAAIEKQH+CZ5A2KAA6JgA9JoN7NgAAOC2Daz0ADDgAADoAAD0sg3Y9AAwiAAAuAAA6KwA9KwBCKyGwQABoQH+DApBCAAw6AAA2KYQXsEAAAJA2AAA9AAAkJgAwLYJHsEB/FJA2IQA6IQA/IYI5NgAAOgAAPwAMNiEAOiEAPyGCMjYAADoAAD8ADTYjADojAD8jgjk2AAA6AAA/AAw2IgA6IgA/IoIlNgAAOgAAPwAbOCQAPCQAQSSCTyQAADAAADgAADwAAEEAADYjADojAD8jErBAAIFuQH+FbEAAAJA2AAA6AAA/AAAlKwAxM3WwQH+DHJA2LAA6KQA9KYN6NgAAODGDdTgAADoAAD0AAD8zg3olAAAxAAA/AAA9LwBCLwBGLx+wQABfQH+DDJBGAAw9AAA6MYQXsEAAAJA6AABCAAAnKQAzMUOwQH+CGJA2KAA6KAA/KII5NgAAOgAAPwAMNigAOigAPyiCMjYAADoAAD8ADjYrADorAD8rgjk2AAA6AAA/AAw2KQA6KQA/KYIkNgAAOgAAPwAbOCoAPCoAQSqCTycAADMAADgAADwAAEEAADYqADoqAD8qELBAAIEFQH+BKZA2AAA6AAA/AB09KwBCKwBGK4JBQgAARgAMPQAAPy0AQi0ARi2BLT8AAEIAAEYAAEEmB7BAACiQRCcvSSgvTSoJsEB/jmVAAB+QQQAARAAASQAATQAAQCEjsEB/BZBEIihGIidJJChMJYdJQAAARAAARgAASQAATAAAPyEQsEAAHJBCIi1EIgewQH8lkEkkLEsljnKwQAANkD8AAEIAAEQAAEkAAEsAADgbUD8cFbBAfz6QQh5YSB+MEbBAAACQOAAAPwAAQgAASAAAJSB7sEB/MJAsHoEsLAAAMR6BKyUAADEAADUegSw1AAA4HoErOAAAPR6BNT0AACkhDrBAAFtAf0KQMBqBLDAAADUbgSspAAA1AAA4HIErOAAAPB6BLDwAAEEfgTFBAAAsIg2wQABXQH9KkDQggS00AAA4IIEuLAAAOAAAOyCBLTsAAEAggUJAAABEIIE+RAAMsEAAAJAlIWqwQH9CkCwegSssAAAxHoEsJQAAMQAANR6BKzUAADgegSs4AAA9HoE0PQAAKSESsEAAPEB/VpAwHoEkMAAANR6BJCkAADUAADgfgSQ4AAA8IIEkPAAAQSCBMkEAACwiDbBAAElAf02QNCCBIzQAADgggSMsAAA4AAA7IIEjOwCBIEAggSCwQAAAkEAAACUhgQywQH8SkCUAACwhgR8sAAAxIYEfMQAANSGBHzUAADghgRw4AAA9IYEfPQAAQSIJsEAAUkB/P5BBAABEIoEbRAAAQSKBG0EAAD0igRo9AAA4IoEbOAAANSSBGzUAADgkCbBAAHFAfyWQOAAANSSBIDUAADEkgR8xAAAsJIEgLAAAMSSBITEAACwlgSssAAAnJQywQABGQH9KkCcAAC4lgRsuAAAzJYEZMwAANyWBGjcAADolgRU6AAA/JYEePwAZsEAAVEB/LJA/JIEZPwAAOiSBGToAADcigRk3AAAzIoEaMwAALiKBHy4AACchCrBAAEZAf0mQJwAALiGBGS4AADMhgRozAAA3IYEbNwAAMyGBHDMAAC4hgSUuAAAsJQewQABIQH9FkDMhgRQzAAA2IYEUNgAAOiGBFDoAADwhgRM8AABCIYEbLAAAQgAAKiYJsEAAYEB/K5AxIIEUMQAANiGBEzYAADoigRQ6AAA9IoEUPQAAQiSBHSoAAEIAACkoD7BAAFpAfyuQMCSBFDAAADUlgRk1AAA4JoEaOAAAPCeCRikAADwAC7BAAAqQLCVFsEB/T5AzIYETMwAANiGBFDYAADohgRQ6AAA8IYEUPAAAQiKBE7BAAAeQLAAAQgAAKidwsEB/JJAxIoERMQAANiWBEjYAADomgRI6AAA9JoESPQAAQieBDbBAAAuQKgAAQgAAKSx4sEB/G5AwJ4EUMAAANSiBETUAADgrgRE4AAA8LIIxsEAAAJAnLRMpAAA8AIECLigJsEB/gQuQLgAAMyiBFTMAADYogRQ2AAA6KIEVOgAAPyiBFCcAAD8AAEI8FbBAAHCQQgCCLkE6gzNBAAA+OYMzPgAAPzqDJj8AAD43ZbBAfyiQQiuBDUIAAEYrgQFGAAw+AABGK4ENRgAATiuBDU4AAFIrgQw/MgewQABXQH8vkEImgQ1CAABGJoEBRgAMPwAARiaBDUYAAE4mgQFSAAxOAABSJoESUgAAOCwAPCwUsEAARUB/N5A8AABAJYESQAAARCSBFDgAAEQAAEgigRVIAABMIoEbTAAAUCGBGVAADDErDrBAAIEPkDglCLBAf4EPkDgAAD0lgRQ9AABBJYETQQAARCWBEkQAAEklgRAxAABJAAA1JwA4LguwQABNQH83kDgAADwmgQ88AABBKIEOQQAARCqBD0QAAEgsgQ9IAABNLoESNQAATQAAOCoAOzISsEAAS0B/LpA7AABAK4ELQAAARCuBEUQAAEcrgRFHAABMK4EcTAAAUCuBEVAADDgAADEwA7BAAEhAf0SQOCuBEDgAAD0rgQ89AABBK4EQQQAARCuBD0QAAEkrgRAxAABJAAA1KwA4MwqwQAAzQH9SkDgAADwogQ88AABBKoEPQQAARCuBD0QAAEgsgQ5IAABNLYETNQAATQAAOC0AOzYNsEAAbEB/DZA7AABALYEGQAAARC2BBkQAAEctgQVHAIEBTC2BAbBAAACQOAAATAAAOywAPTROsEB/NZA9AABAMoEDQAAARDKBAzsAAEQAAEcygnRHAAA9LABANA+wQABJQH8lkEAAAEQyfEQAAEcyfT0AAEcAAEkygmlJAABALgBENwiwQABQQH8kkEQAAEc0fEcAAEk0fEAAAEkAAEw0gnNMAABEOQqwQAByQH8AkEU2fEUAAEk2fEQAAEkAgnNCOAqwQABOQH8kkEU0fEUAAEk0fEIAAEkAgnRBLwBCOAqwQABAQH8ykEIAAEU0fEUAAEk0fEEAAEkAgnpAOAmwQAA5QH86kEI0e0IAAEU0fEAAAEUAgnI/LwBCOA6wQABCQH8rkEIAAEU0fEUAAEk0ez8AAEkAgnM9LwBAOBSwQABUQH8WkEAAAEU0fkUAAEk0fj0AAEkAAEw0fkwAggc7OASwQABiQH8WkD80ez8AAEI0b0IADDsAgnM5OA6wQABJQH8kkD00fD0AAEA0ezkAAEAAgnM4OAawQABpQH8PkD00fj0AAEA0fjgAAEAAAEU0fkUAghOwQAAAkDY4U7BAfzmQPSuBDD0AAEAtEbBAADpAf0KQQAAAQi6BDEIAAEUxgQlFAABJMoEKSQAATDIssEAAVkB/EZBMAABOMoETTgAATDGBE0wAAEkwB7BAAHJAfxqQSQAARS6BCkUAAEIugQlCAABAK4EKQAAAQiqBCkIAAEAogQlAAAA9JxuwQABHQH8okD0AADkmfTYADDkAADYlgQo2AAAqKwiwQABUQH8xkCoAADEmgQ0xAAA0JxWwQABXQH8hkDQAADYogQw2AAA5KoELOQAAPSuBCz0AAEAqGrBAAHNAfwmQQAAAPSqBFT0AADkogRU5AAA2KIEVNgAANCcIsEAAQ0B/QZA0AAAxJoELMQAAKiUTsEAAYEB/GZAqAAAxIoELMQAAKiUasEAAVkB/IZAqAAAxIoERMQAAKiWBGCoAADEigRewQAAAkDEAACwggSmwQH8AkCwAADMfgSgzAAAsIYEpLAAAMx+BKDMAACwhgSQsAAAzIIEjMwAALCISsEAAfEB/CJAsAAAzIIEXMwAALCKBFywAADMigRczAAAsJIEULAAAMyKBFTMAACwhDLBAAERAf0aQLAAAMx+BFjMAACwhgRYsAAAzH4EWMwAALCGBHiwAADMfgR8zAAAsIAiwQAB/QH8ckCwAADMfgSMzAAAsIYEjLAAAMx+BIzMAACwhgSAsAAAzIIEfMwAALCIbsEAAWEB/I5AsAAAzIIEWMwAALCKBFiwAADMhgRYzAAAsJIEVLAAAMyKBFDMAACwhF7BAAFRAfyuQLAAAMx+BFjMAACwhgRYsAAAzH4EWMwAALCGBGSwAADMfgRozAAAsJQewQACBAEB/EpAsAAAnIYEZJwAALCWBEiwAADMkgRIzAAAsJYETLAAAMySBEjMAADgnDLBAAERAf0WQOAAAMyKBFjMAADglgRM4AAA/IoETPwAAOCSBETgAADMigRIzAAA4JQ2wQABSQH80kDgAADMigRMzAAAsIoESLAAAMyGBETMAACwigREsAAAnIYEQJwAALCUCsEAAXEB/M5AsAAAnIYESJwAALCWBESwAADMkgREzAAAsJYERLAAAMySBETMAADgnC7BAAE5Afz2QOAAAMyKBFzMAADglgRM4AAA/IoETPwAAOCSBEjgAADMigRIzAAA4JQuwQABFQH9GkDgAADMlgRYzAAA4IoETOAAAMyGBEzMAADgigRc4AAAzIYEmMwAANigAPSgNsEAAV0B/hAeQNgAAOCeCLDgAADoqC7BAAFhAf4N1kD0ADDoAAD0ogik9AAA8KAiwQABeQH82kD8egRw/AABCHoEdQgAARh6BHEYAgks8AAA2KAA9KAuwQABSQH+EF5A2AAA4J4I2OAAAOiocsEAAfEB/g2SQPQAMOgAAPSiCWz0AADwoG7BAAGZAfyiQPx6BKD8AAEIegSlCAABGHoEoRgCDELBAAACQPAAAQixzsEB/MJBGJYEdRgAASSWBHEkAg0ZCAAxCJBmwQABYQH8vkEYggRtGAABJIIEaSQCDREIADEIlDLBAAFNAf0GQRh+BGkYAAEkfgRtJAINNQgAMQicOsEAAakB/MJBFHoEgRQAASR6BIUkAg1VCAAxCIg2wQABKQH9PkEUegSZFAABJHIElSQCDZkIADEIiCLBAAGpAfzuQRRyBMkUAAEkcgThJAIUSsEAAAJBCAABBIIEFsEB/cpBEIIFaRAAASCCBSEgAAE0ggT9NAABQIIE4UAAAVCCCC1QAiipBAAxBHRCwQACKGZBBAAxBHk+wQH99kEUegUdFAABIHYE/SAAASxyBP0sAAE0bgUJNAABRG4FGUQA8sEAAZkB/iEaQQQAMQRyJZ0EADLBAAACQQR2BJLBAfyKQRB2BQUQAAEYcgTxGAABJHIE9SQAATRuBQU0AAFAbgURQABqwQACBRkB/iEOQQQAMQRyKD7BAAACQQQAAPxyBA7BAf0WQQhyBQUIAAEQagThEAABIGYE4SAAASxmBPUsAAE4XgUJOAAqwQACBC0B/iFKQPwAMPxuJdLBAAACQPwAAPSBLsEB/d5A/IIE9PwAAQiCBOkIAAEYggTtGAABJIIE9SQAASyCBQEsADbBAAIMcQH+Ca5A8GCmwQAA5kD8YYEEYXUQYWj0AAEgYiHk8AAA/AABBAABEAABIAAAwHn2wQH9CkDYegTc2AAA6HYE2OgAAPB2BNjwAAD8cgTs/AABCHIE8QgAARh0TsEAAd0B/iA6QMAAARgAANR0APB0APx0ZsEAAgQlAf4d3kDUAADwAAD8AADgeF7BAAEtAf2KQOhyBPzoAAD0cgT09AABBG4E9QQAARBuBPEQAAEYbgT5GAA6wQABrQH+FOkAATJA2GwuwQH9WkDobYT0bXzgAAD8biGawQAAAkDYAADoAAD0AAD8AADUdgRywQH8gkDgdgTo4AAA6HIE2OgAAPRyBOD0AAEEbgTpBAABEG4E/RAAdsEAAckB/iCmQNQAAMyAANiAAPCArsEAAgU1Af4NwkDMAACwgh3mwQAAAkDYAADwAACUchAiwQH+CcJBBIQBEIYRrOxyLKyUAACwAiwmwQAAAkDsAAEEAAEQAACoaADEfgk+wQH9akDEADDEVADYVADoVAD0ZhwmwQACCO0B/h16QKgCKHLBAAACQMQAANgAAOgAAPQAALCGBdLBAf4FakDUfADgfhyg1AAA4AAA7GgA9HwBBHxmwQACBb0B/iC6QPQAAQQAMLAAAPR4asEAAgglAf4gekDsAAD0AAC4fGbBAAIIDQH+BGJA1FQA6GQA/GYcGsEAAiimQLgAAPwAAPR6LFLBAfwCQNQAAOgAAPQAAKSKMKLBAAIMHQH+HdkAAgn5Af4dYkCkAACciDLBAAII0QH+JVpAzGRywQACCakB/iASQJwAAMwAAPxoQsEAAgxFAf4doQAAAkD8AACwigS6wQH+EKpAzH4Y+MwAAUBkjsEAAggFAf4l6kCwAAFAAADgZL7BAAIEyQH+LA0AAAJA4AAAlH4IjsEB/AJAsG4FsLAAAMRqBZDEAADUagV41AIMuJQAAKR8TsEAAgRxAfzaQMByBVTAAADUbgVA1AIRYKQAAJR8PsEAAgUVAfw6QLByBTiwAADEcgUsxAAA1G4FJNQCDCbBAAACQJQAAKR+BLrBAfzWQMByBUDAAADUcgUs1AIR9KQAALB8MsEAAgVRAfwCQNByBTzQAADgcgVI4AAA7G4FVOwAAQBuBakAAAEIbgXhCAABEGyGwQACBdEB/iF+QLAAARAAAMR8RsEAAgWJAfw+QOB6BZzgAAD0agWA9AABBGoFaQQCDIzEAADUfG7BAAIE9QH8NkDwcgVU8AABBG4FRQQCEWDUAADEfDbBAAIEtQH8nkDgcgU44AAA9HIFMPQAAQRuBSEEAgwoxAAA1Hw2wQACBKkB/LJA8HIFPPAAAQRyBTEEAhH01AAA4HxawQACBNUB/FZA7GYFOOwAAQBmBUkAAAEQYgVVEAABHGIFrRwAATBaMXzgADEwAADgfVrBAAHVAfxWQOxmBTjsAAEAZgVJAAABEGIFVRAAARxiBa0cAAEwWjGs4AABMAAAsHosVLAAAJSELsEAAgTdAf0eQLBqCCiwAADEYggkxAAA1FoIKNQAAOBWCCTgAAD0Uggo9AABBG4QrQQAARBaELEQAAEkWhCslAABJAABNG4QyTQAAUBaERFAAAFUWg2xVAAA9FFVEFjewQAAokEkWgQBNGYRxsEB/nDSQPQAARAAASQAATQCHQ7BAAAD/LwA=' },
  { id: 'campanella', title: 'ラ・カンパネラ', composer: 'リスト', theme: 'ember', dur: 247,
    midi: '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AABQNk1cM0JcAAxcM0JcAAxcM0dcAAhQAABVNmlcNgBhNl9cAABhAAxcNgBhNmBcAABhAAxVAABcNgBhNmNcAABhAAxcNABhNGhcAABhAA1cNgBhNn5cAABhAA5eKABhKE1hAABjKE1eAABjAABdJwBhJ0xhAABjJU1dAABjAABcJQBhJUlhAABjJElcAABjAABbJABhJElhAABjJEdbAABjAABaIwBhI0ZhAABjI0ZjAABhIkdhAABjIkdaAABjAABcJQBfJUpfAABhJUtcAABhAABbJABfJEtfAABhJElbAABhAABaJABfJElfAABhJEhaAABhAABZIwBfI0lfAABhI0hZAABhAABXIgBfIkZfAABhIkZhAABfIUtfAABhIUtXAABhAABaJQBeJUpeAABfJUpaAABfAABZJABeJEpeAABfJEpZAABfAABXJABeJEheAABfJEhXAABfAABWJABeJEdeAABfI0hWAABfAABVIwBeI0VeAABfIkVfAABeIkteAABfIEpVAABfAABZJQBcJUlcAABeJUhZAABeAABXJABcJElcAABeJEdXAABeAABWIwBcI0dcAABeIkdWAABeAABVIQBcIUdcAABeIEhVAABeAABTIABcIEhcAABXJEhXAABYJ0pYAABZKUlTAABZAABaK0ZaAABcK0ZcAABaK0VaAABcK0ZcAABOO0daLUdaAABcLUZcAABaLUdOAABaAABPPEdbL0dbAABcL0ZcAABbL0dPAABbAABQP0hcM0dcAABdM0hdAABcMjtQAAxcAABdMkhdAABcMUlcAABdMUldAABcL0lcAABdLztdAABcLjtcAABdLjtdAABcLTxcAABdLTtdAABcLVBcAABdLVFdAABcLVBcAABdLVBdAABcMwBmPU1cAABdM0xdAABcM0xcAABmAABdM0xdAABcLwBkPExcAABdL01dAABcL0xcAABkAABdL0hdAABcMwBjPUlcAABdM0ldAABcM0hcAABjAABdM0ldAABcLwBhOUlcAABdL0ldAABcL0pcAABhAABdLktdAABcLgBjN0tcAABdLkxdAABcLVJcAABjAABdLVJdAABcLgBkOEpcAABdLktdAABcLUpcAABkAABdLUpdAABcMwBhM4EkXAAAYQCBJE88T1svT1sAAF0vTl0AAFsvT08AAFsAAE4/SlozSloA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AFgpX1gAAFcpX1cAAGMtSWMAAGQtSmQAAGMtSmMAAFctSlcAAEctAFAtgQ9HAABQAABLKQBTKYEPSwAAUwAAUC4AVy6BbFAAAFcAT2MtS2MAAGQsTGQAAGMsS2MAAFcsTFcAAEYoAE8ogRtGAABPAABJJABSJIEaSQAAUgAATygAVyiCD08AAFcAhy9LNktXK0tXAABYK0pYAABXKz5XAAxLAABXPEljLkhXAABjAABkLktkAABjLkZjAABXPEhjLEhXAABjAABkLElkAABjLEhjAABVN0hhLEhVAABhAABjLEZjAABhLUZhAABTO0hfLUhTAABfAABhLUhhAABfLkhfAABTNkhfKEdTAABfAABhKUhhAABfKUhfAABSN0ZeKEZSAABeAABfKEZfAABeKUZeAABQO0hcKUhQAABcAABeKUheAABcKUhcAABPO0hbKUlPAABbAABcKUhcAABbKUhbAABQP0VcK0ZQAABcAABeK0ZeAABcLEVcAABSQ0heM0heAABfM0hfAABeM0dSAABeAABLO0hXLEhXAABYLEhLAABYAABXLEhXAABLO0VXLERXAABYLEVYAABXLUVLAABXAABMPkZYLUZYAABaLUZMAABaAABYLUZYAABLOEVXK0ZXAABYK0ZLAABYAABXK0ZXAABJOEVVK0VVAABXK0VJAABXAABVK0ZVAABHPEZTK0ZTAABVK0ZVAABTKyNHACNTAABHNkZTJ0dTAABVJ0ZHAABVAABTJ0ZTAABGNkZSKUZSAABTKUZGAABTAABSK0dSAABEPERQLUVQAABSLkVEAABSAABQLkVQAABDNkVPK0VPAABQK0VDAABQAABPK0RPAABENEdQKUZQAABSKUdEAABSAABQKUZQAABGNkhSK0hSAABTK0lTAABSK0hGAABSAAA/MU9LJU8/AABLAABMJVBMAABLJUNLAAxLO0ZXK0ZXAABYK0VYAABXKzpXAAxLAABXQEZjNEdjAABkNEpXAABkAABjNEdjAABXP0VjMUVjAABkMUVXAABkAABjMUVjAABVP0ZhMUZhAABjMUZVAABjAABhMUZhAABUPkRgMkRgAABhMkNUAABhAABgMkRgAABUPENgL0RgAABhL0NUAABhAABgL0RgAABRO0NdLkJdAABfLkNRAABfAABdLkNdAABQPkNcLkRcAABdLkNQAABdAABcLkRcAABQO0NcLURcAABdLURQAABdAABcLUNcAABOOUVaKUVaAABcKUVOAABcAABaKURaAABMN0NYLENYAABaLEJaAABYLENMAABYAABJM0NVKEJVAABXKENXAABVKENJAABVAABLNkJXKUFXAABYKUJYAABXKUJLAABXAABMN0NYLUJYAABaLUNaAABYLUNMAABYAABLNEJXKENXAABYKENYAABXKEJLAABXAABJMUNVJUNVAABXJUJXAABVJT5LKwRJAABVAD1LAAVXK0FXAANMLEFMAAFNLDhOLQlNADhOAAZPLT9QLQJPAD9QAABRLUBRAANSLjtTLwVSADpTAAZULzxVMQRUADZWMQZVADlWAAVXMkBXAABYMj1ZMwJYAD1ZAAZaNDpbNAVaADpbAAFcNj5dNgFcADpeNgNdADxeAAJfNj1gNwFfADphOANgADthAAhiOUBjOwZiAD5mPwJjAD9mAARkPkBkAAJhPTtePAZhADteAAJbOUBWOAFbAD9WAAZXNz5aPQNXAD5aAAJYPEFYAAFVOz1SOQNVAD5SAANPPD5MNwNPAD5MAAVJNj1GMwNJADpDMQRGAD1DAAhAL0A9LQFAAEE6LAY9AEg6AAc3KVo3AIIwOylWOwAAPylVPwAARClWRACCAEcpVUcAAEspWEsAAFMtYVMAAFAogk9QAIE+RyUAUyViRwAAUwAhRykAUyliRwAAUwAgRy0AUy1iRwAAUwAhRy8AUy9hRwAAUwAhRzMAUzNmRwAAUwAiU0JmUwAiQjFiQgAhRzIATjxeRwAATgAgQjFkQgAhU0BhUwAgQjFhQgAgVUdhVQAhQjFhQgAgSTYATkBhSQAATgAgQjFkQgAgVUZeVQAgQjJeQgAfV0mBBlcAAEI8YEIAH0s8X0sAH1M7XVMAH1c5W1cAH18+W18AgTtLJQBXJWBLAABXACBLKQBXKWBLAABXAB9LLQBXLWBLAABXACBLLwBXL2BLAABXACBLMwBXM2NLAABXACFXRmNXACFGMWJGACFLMgBSPF9LAABSACBGMWNGACFXRmFXACFGMWFGACBZTGFZACBGMWFGACFNNgBSQGFNAABSACBGMWRGACBZSF5ZAB9GMl9GAB9aT4EFWgAARjxgRgAgTjxfTgAfVztdVwAfWjtbWgAfYz5bYwCBO04lAFolX04AAFoAIE4pAFopYE4AAFoAIE4tAFotYE4AAFoAIE4vAFovX04AAFoAIE4zAFozZE4AAFoAIVpGY1oAIUkxYkkAIU4yAFU8X04AAFUAH0kxZEkAIVpGYVoAIEkxYUkAIVxMYVwAIEkxYUkAIFA2AFVAYVAAAFUAIUkxY0kAIFxIX1wAH0kyXkkAIFUsAFosAF4sX1UAAFoAAF4AIFUvAFwvAF8vYVUAAFwAAF8AIFU0AF40AGE0YlUAAF4AAGEAIFU0AF40AGE0YlUAAF4AAGEAIVUyAFwyAF8yXlUAAFwAAF8AH1UvAFovAF4vX1UAAFoAAF4AH1MuAFcuAFwuX1MAAFcAAFwAIFUyAFcyAF4yYFUAAFcAAF4AIFc2AF82YFcAAF8AIFc2AF82YFcAAF8AIFUvAFcvAF4vXVUAAFcAAF4AH1MtAFctAFwtXlMAAFcAAFwAH1ItAFUtAFotXlIAAFUAAFoAH1MvAFUvAFwvX1MAAFUAAFwAIFU0AF40YFUAAF4AIFU0AF40X1UAAF4AIFMxAFUxAFwxXlMAAFUAAFwAH1IuAFUuAFouXVIAAFUAAFoAH1AtAFUtAFktXVAAAFUAAFkAH1IuAFUuAFouXlIAAFUAAFoAIFMyAFUyAFwyX1MAAFUAAFwAIFMyAFUyAFwyX1MAAFUAAFwAIE4vAFUvAFcvX04AAFUAAFcAIFAtAFUtAFktXlAAAFUAAFkAIE4yAFUyAFoyggxOAABVAABaAIYnOEAAREBXOAAARAAdOEAAREBWOAAARACCBVBHAFxHggtQAAxcAABaLQBmLVpaAABmAB5aLQBmLVlaAABmAB1YLQBkLVlYAABkAB5YLQBkLVlYAABkAB5XLQBjLVpXAABjAB5XLQBjLVpXAABjAB5VLQBhLVhVAABhAB1VLQBhLVhVAABhAB1XLQBjLVZXAABjABxXLQBjLVZXAABjAB1YLwBkL4IUWAAAZACGHjZAAEJAVzYAAEIAHDZAAEJAVzYAAEIAggVORwBaR4IITgAMWgAAWC0AZC1ZWAAAZAAeWC0AZC1ZWAAAZAAeVy0AYy1ZVwAAYwAdVy0AYy1ZVwAAYwAeVS0AYS1bVQAAYQAeVS0AYS1aVQAAYQAfUy0AXy1YUwAAXwAdUy0AXy1YUwAAXwAdVS0AYS1WVQAAYQAdVS0AYS1VVQAAYQAdVy8AYy+BdVcAAGMAhgMzQAA/QFczAAA/AB0zQAA/QFczAAA/AIIFS0cAV0eBdEsAAFcADEs7AFc7cUsAAFcAJks8AFc8aksAAFcAI0s+AFc+bEsAAFcAJEtAAFdAXEsAAFcAH0xAAFhAfkwAAFgAAEtAAFdAfEsAAFcAAEk/AFU/ekkAAFUAAEc+AFM+eUcAAFMAAEY9AFI9d0YAAFIAAEQ9AFA9dkQAAFAAAEM8AE88gWlDAABPAIZDM0UAP0VXMwAAPwAdM0UAP0VXMwAAPwCCBUtMAFdMgXRLAABXAAxXRQBjRXpXAABjAChXRwBjR3RXAABjACdXSABjSH1XAABjACVXSQBjSWlXAABjACNYSQBkSWJYAABkACFXSQBjSV5XAABjACBVSQBhSV9VAABhAB9TSABfSF9TAABfAB9SSABeSF1SAABeAB9QSABcSFxQAABcAB9PSABbSFpPAABbAB5OSABaSFpOAABaAB5NSABZSFhNAABZAB1MRwBYR1dMAABYABxKRwBWR1pKAABWAB5LSABXSFhLAABXAB1MSwBYS1lMAABYAB5LSwBXS1lLAABXAB1JSQBVSVlJAABVAB1HSABTSFlHAABTAB1GSABSSFlGAABSAB1ESABQSFhEAABQAB5DSABPSFdDAABPAB1CRwBOR1dCAABOAB1BRgBNRlVBAABNAB1ARgBMRlRAAABMABw+SABKSFg+AABKAB0/SQBLSVU/AABLABxASQBMSVdAAABMAB0/SQBLSVY/AABLAB09SQBJSVc9AABJABw7SABHSFc7AABHABw6SABGSFY6AABGAB04SABESFY4AABEAB03SABDSFY3AABDABw2SABCSFY2AABCAB01SABBSFM1AABBABw0SABASFQ0AABAAB0ySAA+SFoyAAA+AB4zSAA/SGEzAAA/ACE0SQBASV40AABAACA0SwA/S1k0AAA/AB00TAA9TFk0AAA9AB00TQA7TVg0AAA7AB01UAA6UFc1AAA6AB01UQA4UVY1AAA4AB03UYFjNwAAMlEAPlFmMgAMPgBxM1EAP1FlMwAMPwBwOVEARVFkOQAMRQBvOlEARlFjOgAMRgBvPlEASlFiPgAMSgBtP1EAS1FhPwAMSwBsRVEAUVFfRQAMUQBqRlEAUlFeRgAMUgBpSlIAVlJcSgAMVgBoS1MAV1NbSwAMVwBmUVQAXVRZUQAMXQBjUlQAXlRnUgAMXgBzVlwAYlxgVgAMYgBtV1kAY1lgVwAMYwBsVl0AYl1eVgAMYgBxV1YAY1ZkVwAMYwBxVlcAYldjVgAMYgBvV1QAY1RvVwAAYwBwV1QAY1RuVwAAYwBuV1YAY1ZuVwAAYwBvV1cAY1duVwAAYwBuV1kAY1lvVwAAYwBuV1kAY1luVwAAYwBvV1oAY1puVwAAYwBuV1oAY1pvVwAAYwBwV1sAY1txVwAAYwByV1wAY1xyVwAAYwBzV1wAY1xzVwAAYwB1V10AY111VwAAYwCBBldRAGNRXlcAAGMAH1dNAGNNXlcAAGMAH1dRAGNRXVcAAGMAH1dMAGNMXVcAAGMAH1dPAGNPXFcAAGMAHldMAGNMW1cAAGMAHldNAGNNW1cAAGMAHldMAGNMWVcAAGMAHldLAGNLUVcAAGMAG1dJAGNJUVcAAGMAHFdJAGNJUVcAAGMAHFdIAGNIUlcAAGMAG1dIAGNIUlcAAGMAHFdGAGNGUlcAAGMAG1dHAGNHUVcAAGMAHFdFAGNFUVcAAGMAG1dMAGNMYVcAAGMAIVdGAGNGYVcAAGMAHldGAGNGWVcAAGMAHldGAGNGWFcAAGMAHldCAGNCWVcAAGMAHVdCAGNCWVcAAGMAHlU/AGE/VVUAAGEAHFU+AGE+VlUAAGEAHFNCAF9CVFMAAF8AHFNCAF9CVFMAAF8AHFNCAF9CVFMAAF8AHFNCAF9CVFMAAF8AHFI+AF4+VFIAAF4AHFI+AF4+VVIAAF4AHFA/AFw/UlAAAFwAHFA/AFw/UlAAAFwAHE8+AFs+Uk8AAFsAHE8+AFs+Uk8AAFsAHFA+AFw+UVAAAFwAG1A+AFw+UlAAAFwAG1JCAF5CUlIAAF4AHFJCAF5CU1IAAF4AG0s+AFc+U0sAAFcAHEs+AFc+U0sAAFcAG0s+AFc+UUsAAFcAG0s+AFc+UUsAAFcAGkxAAFhAUUwAAFgAG0xAAFhAUUwAAFgAG0tAAFdAUUsAAFcAG0s+AFc+UUsAAFcAG0k+AFU+UUkAAFUAG0k+AFU+UEkAAFUAG0c/AFM/UUcAAFMAG0c/AFM/UkcAAFMAG0c/AFM/UUcAAFMAG0c+AFM+UUcAAFMAG0Y/AFI/UEYAAFIAG0Y/AFI/UEYAAFIAGkRBAFBBUUQAAFAAG0RBAFBBUUQAAFAAGkM+AE8+UEMAAE8AG0M+AE8+UEMAAE8AGkQ/AFA/T0QAAFAAG0Q/AFA/T0QAAFAAGkZBAFJBUUYAAFIAG0ZAAFJAUkYAAFIAHD87AEs7VT8AAEsAHD87AEs7Vz8AAEsAHUs/AFc/aEsAAFcAIks/AFc/Z0sAAFcAIldNAGNNYFcAAGMAH1dNAGNNYFcAAGMAIFdNAGNNYFcAAGMAIFdNAGNNX1cAAGMAIFVLAGFLX1UAAGEAH1VLAGFLXlUAAGEAH1RLAGBLXFQAAGAAH1RLAGBLXFQAAGAAHlRIAGBIXFQAAGAAH1RIAGBIXFQAAGAAHlFHAF1HXVEAAF0AH1FHAF1HXVEAAF0AH1BJAFxJWVAAAFwAHlBJAFxJWlAAAFwAHVBJAFxJWlAAAFwAHVBJAFxJWlAAAFwAHU5MAFpMXE4AAFoAHk5MAFpMXE4AAFoAHkxRAFhRgX9MAABYAABAMQBFMQBJNl1AAABFAABJACBAMQBFMQBJNl1AAABFAABJACBAMwBFMwBLOFxAAABFAABLAB9AMwBFMwBLOF1AAABFAABLAB5ANgBFNgBMPlxAAABFAABMAB5ANgBFNgBMPltAAABFAABMAB5ANQBFNQBLPFtAAABFAABLAB5ANQBFNQBLPFpAAABFAABLAB5AMgBFMgBJN1tAAABFAABJAB5AMgBFMgBJN1pAAABFAABJAB4/LQBELQBHLQBLNIEGPwAARAAARwAASwAAQDYATDZ4QAAATAAAQTYATTZ4QQAATQAAQjcATjd4QgAATgAAQzkATzl4QwAATwAARDsAUDt4RAAAUAAARTwAUTx4RQAAUQAARj4AUj54RgAAUgAARz8AUz92RwAAUwAASEAAVEB3SAAAVAAASUIAVUJ2SQAAVQAASkMAVkN2SgAAVgAASz4ATz4AUj4AVz51SwAATwAAUgAAVwAATEcAWEd0TAAAWAAATUgAWUh0TQAAWQAATkgAWkhyTgAAWgAAT0sAW0tyTwAAWwAAUEwAXExzUAAAXAAAUU0AXU11UQAAXQAAUk8AXk95UgAAXgAAU1EAX1F8UwAAXwAAVVMAYVN/VQAAYQAAVlYAYlaBBFYAAGIAAFdaAGNagQVXAABjAAw7WQA/WQBEY4IEOwAAPwAARACBe0dKAEtKAFNZgTRHAABLAABTADxGRABLRABSUHdGAABLAABSAABHRABTUHVHAABTAABJSwBVWoEzSQAAVQA7R0QAS0QAU1B0RwAASwAAUwAARkQAUlB0RgAAUgAAR0QAS0QAU1FyRwAASwAAUwAASUcAVVR4SQAAVQAAS00AV1uBMEsAAFcAO0lGAFVTdEkAAFUAAEdFAFNSdEcAAFMAAEZEAEtEAFJRc0YAAEsAAFIAAEdEAFNReUcAAFMAAElKAFVZgTJJAABVADxHRABLRABTUXRHAABLAABTAABGRABSUXlGAABSAABHPgBLPgBTWXRHAABLAABTAABGOwBSU3ZGAABSAABEOwBQU4FxRAAAUAAAUz4AVz4AX1mBMlMAAFcAAF8APFI5AFc5AF5RclIAAFcAAF4AAFM5AF9ReFMAAF8AAFVAAGFbgTBVAABhADpTOABXOABfT3RTAABXAABfAABSOABeT3RSAABeAABTRABXRABfUXVTAABXAABfAABVRwBhVHNVAABhAABXTQBjW4EvVwAAYwA7VUQAYVB0VQAAYQAAU0QAX1B0UwAAXwAAUkQAV0QAXlB1UgAAVwAAXgAAU0QAX1ByUwAAXwAAVU0AYVuBL1UAAGEAO1NFAFdFAF9SclMAAFcAAF8AAFJGAF5Td1IAAF4AAFNNAFdbAF9bdFMAAFcAAF8AAFJGAF5TdlIAAF4AAFBGAFxTgX1QAABcAAA/RABHRABLUYFlPwAASwAMRwAAPzwARjwAS0doPwAASwAMRgAAPzwARzwAS0dvPwAASwAMRwAAP0IASU4AS06BZD8AAEsADEkAAD89AEc9AEtJaD8AAEsADEcAAD89AEY9AEtJcD8AAEsADEYAAD9DAEdPAEtPbT8AAEsADEcAAD89AEY9AEtJcT8AAEsADEYAAD89AEQ9AEtJgXc/AABEAABLABtLXABQXABXbIFASwAAUAAAVwBAPzwARjwAS0dxPwAASwAMRgAAPzwAR0cAS0d6PwAASwAMRwAAP0IASUIAS06Bbj8AAEsADEkAAD89AEc9AEtJbj8AAEsADEcAAD89AEY9AEtJeD8AAEsADEYAAD9DAEdDAEtPdT8AAEsADEcAAD89AEY9AEtJdD8AAEsADEYAAD89AEQ9AEtJgW0/AABEAABLABpLXABQXABXbIExSwAAUAAAVwA7P0MAR0MAS09kPwAASwAMRwAAPz0ARj0AS0lrPwAASwAMRgAAPz0ARD0AS0mBXj8AAEQAAEsAGFBfAFdfAFxxgTFQAABXAABcADo/QwBHTwBLT2Q/AABLAAxHAAA/PQBGPQBLSWo/AABLAAxGAAA/PQBEPQBLSYFZPwAARAAASwAZU2EAV2EAX3OBLlMAAFcAAF8AOj9DAEdDAEtPYj8AAEsADEcAAD89AEY9AEtJbT8AAEsADEYAAD89AEQ9AEtJgWA/AABEAABLAB1XYwBcYwBjdYNzVwAAXAAAYwAMV1QAXFQAY2SBF1cAAFwAAGMAEFdWAFxWAGNmgRdXAABcAABjABFXVABcVABjZIEXVwAAXAAAYwARV1YAXFYAY2aBFlcAAFwAAGMAEVddAFxdAGNugRVXAABcAABjABJXYQBcYQBjc4FtVwAAXAAAYwCDWDtWAD9WAERmgXM7AAA/AABEAINmUFMAU1MAV2MAXGiLMVAAAFMAAFcAAFwAAP8vAE1UcmsAACqDALBAfwCQPxgASxyCGT8AAEsAXj8YAEscghk/AABLAF4/GABLHIIZPwAASwCJZz8YAEsdghM/AABLAFs/GABLHYITPwAASwBbPxgASx2CEj8AAEsAiSU/FgBLG4ITPwAASwCGUz8VAEsZglg/AABLAI4osEAAkR5AfwOQOCVMPydLRyhKsEAAgQqQOAAAPwAARwCEDjsjDbBAfzqQRCRHSyWBALBAAFmQOwAARAAASwCEDT8kCbBAf0KQRidMTymBHLBAAD6QPwAARgAATwCEYUMkE7BAfzqQRieBQrBAABSQQwAARgCFI0QrgVdEAIQOOyQWsEB/N5A+JE1BJ2WwQAB+kDsAAD4AAEEAhGs/IR+wQH8xkEMjfbBAAHmQPwAAQwCLVTgkLbBAfx+QPyVLRyiBTLBAAAiQOAAAPwAARwCEDTskEbBAfzeQRCVHSymBZDsAAEQAAEsABbBAAIQNkD8kF7BAfzWQRidMTymBUrBAAAeQPwAARgAATwCEW7BAfwyQQyVORieBWbBAAAyQQwAARgCFMkQjAEcnL7BAf4EBQAAkkEQAAEcAgmewQH+BFEAAgRuQPx4AQx4ASSKBXz8AAEMAAEkAgy+wQH+BIkAATZA4KDuwQH84kDgAJz8jdD8AJ0cjdkcAJ1Ajd1AAMrBAAIlEkCwnLbBAf4ElkCwARzMiADslgV8zAAA7AA6wQACCcJAvJzqwQH+BGZAvAEg4IgA/JYFSsEAAEZA4AAA/AIJ7MycusEB/gSqQMwBLOiIAQyWBXbBAAAWQOgAAQwCDAUMhAEYkM7BAf4EkkEMAAEYASkMhAEYkgWJDAABGADGwQACCSJBEKC+wQH+BLJBEAEtEKIFhsEAAAJBEAIJ+OyAAPiAAQSRDsEB/gSGQOwAAPgAAQQBMOyAAPiAAQSSBT7BAABeQOwAAPgAAQQCDBDMfAEMjgW0zAABDAIxXLCcysEB/gSCQLABHMyEAOySBYTMAADsAQrBAAII8kC8nNrBAf4EekC8ARjghAD8kgWQ4AAA/ABuwQACCYpAzJzOwQH+BIpAzAEc6IQBDJIFjOgAAQwBGsEAAgjKQPR8ARB8ARiOBZT0AAEQAAEYATD8fAEQfAEYjgWQ/AABEAABGAExAHwBEHwBGI4FnQAAARAAARgBPPyMARCMARycisEB/aUAAS5A/AABEAABHAIJ7sEB/gRdAAIEMkDMeAD0eAEMiLbBAf3hAADSQMwAAPQAAQwCDObBAf4EkQABSkCwtcywAJjsoErBAf2CQOwCFB1MjdFMAJlcjdVcAJ1wiQrBAADSQXACIc0ctgWBHAEtHL4FhRwBLRzKBX0cASkc2gVpHAIJaOx8APyOBVTsAAD8ARzYfAD8fAEIjgVQ2AAA/AABCAIJdOiAAQCSBVDoAAEAARzYgAEAgAEIkgVQ2AABAAABCAIJcOyMAPyOCGjsAAD8AAEstgVZLAEhLL4FZSwBJSzKBWUsASUs2gVZLAIJYPx8AQiOBUj8AAEIARjofAEIfAEYjgVI6AABCAABGAIJZPiAARCSBUj4AAEQARjogAEQgAEYkgVE6AABEAABGAIJYPx8AQiOCGj8AAEIAAE4tgVVOAEdOL4FWTgBHTjKBVU4AR042gVROAIJYQh8ARiOBUkIAAEYARj0jAEYfAEkjgVE9AABGAABJAIJYQSAARySBU0EAAEcART0gAEcgAEkkgVU9AABHAABJAEpOLmxOACRQLktCLyZQACVSL02wQH+BVJBCAABSAABQLhCwQABckFAAJE4ubE4AJEcubEcAJEkuSjsxJUkAJEsxSLBAf4FZkDsAAEsAAEkuCLBAAGSQSQAkRy5sRwAkRi5sRgAkRy5KPTElRwAlSTFWsEB/gUuQPQAASQAARy4ZsEAAU5BHACRGLmxGACRELmxEACRGLks9LyVGACVHL0SwQH+BXJA9AABHAABCLx6wQABPkEIAJEQvb0QAJTYsAEYxgVk2AABGAEhCMyKwQH9LkEIAJE4zbU4AJUM5FrBAACdAfzCQQwAlTzltTwAwsEAANEB/gWGQQCsARC8WsEAAgUKQQAAARABIPysARC+BWD8AAEQAST0tAEQ0gVo9AABEAEpLL4FYSwBISS+BWEkASDgtAEgzgVlIAEg4AABGL4FYRgBISC+BW0gASz0tAEkzgVhJAEg9AABML4FZTABIQzk5sEB/NpBDACVPOXBPADqwQAAuQH+BWZA/KwBCLxSwQACBQZA/AABCAEg9KwBCL4FVPQAAQgBHOy0AQjSBWDsAAEIASkkvgVJJAEZHL4FTRwBGNi0ARjOBVUYARzYAAEQvgVVEAEdGL4FZRgBLOy0ARzOBWEcASDsAAEsvgVlLAEg+OWo+ACRKNGtKAG6wQH+BT5A3LQA/NBawQACBQJA3AAA/AEc4LQBBNIFWOAAAQQBHOjQAQzmBVDoAAEMARzo1AEM7gVM6AABDAEc7NQBEO4FVOwAARABHPTQARjmBUD0AAEYAgls+LQBBNIFQPgAAQQBFPzIAQzeBUT8AAEMAgl1KOSGwQH9JkEoAI1Y0alYAObBAAChAf4FckEMpAEstDbBAAIFJkEMAAEsAR0QpAE0tgVVEAABNAEdGLQBPM4FURgAATwBGRi0ATzSBUkYAAE8ARkctAFA0gVdHAABQAEdJLQBRM4FRSQAAUQCCW0oqAE0ugVBKAABNAEZLKgBPLoFTSwAATwBGSjkVsEB/U5BKACNWNGhWACNLNAiwQAA1QH8rkEsAI1c0aFcALLBAAIINkEs4FLBAf1SQSwAiVzNpVwAiTDkPsEAAI0B/N5BMACJYNmhYACqwQACCD5BMO0KwQH8mkEwAI1g2aFgAI00+CrBAAFJAfwuQTQAjWTloWQA9sEAAgXmQTj0TsEB/U5BOACNaOGZaACuwQACCCZBPQDSwQH8xkE8AIls8ZlsAOrBAAIF2kFBGNLBAfzGQUAAiXEFlXAAysEAAmx5Af4dCkD8xFLBAAD5Af3aQPwBCSzaBSEsAgk1JM4FHSQBCOCoARzYnsEAANEB/ZZBHAEGwQAAAkDgAAEcygUVHAEJGM4FJRgBEOyUARDaBQkQAQDsAAEM2gUdDAEJEOYFGRAAAQy1CRj47sEB/gVCQQwAARgAAPzYPsEAAgTmQPwBCPzaBSj8AQzcsAEA4gUdAAEI3AAA/NIFGPwBCPTSBRj0AQjgsADs2MLBAf36QOwBbOAAAOzILsEAAgTuQOwBCOjGBRjoAADQtQjg2gUg4AEM0AAA3MoFMNwBDOC8+sEB/gRSQOABGsEAAAJA3KAA6MlywQH+BQJA3AAA6AAAzLQ2wQACBAZAzAIJcPzlGPwAMSziBRksAgkdJM4FFSQA1OCoARzZrsEB/V5BHAEE4AABHMhKwQACBNZBHAEJGM4FKRgBDOyUARDaBR0QAQjsAAEM2gUZDAEJEOYFGRABDQygARj5CsEB/gUiQQwAARgAAPzYUsEAAgTSQPwCCUD0tAEQoAEYtgXxEAABGAAw9AAA/LABEJQBGK4F9RAAARgAMPwAAQCwARCUARiuBf0QADEAAAEYAAD8sAEQsAEcygh0/AABEAABHAIQ0PyoAQyoASS6CIz8AAEMAAEkAhFQ4NECwQH8skDgAJD8vaz8AI0cvaUcAI1AvaFAAglmwQACGSZAsNi+wQH+BZ5AsAAAzLAA7MhewQAB0kDMAADsAgQszLAA7MoEIMwAAOwCBCC82KLBAf4FrkC8AADgsAD8yDbBAAHmQOAAAPwCBBzgsAD8ygQY4AAA/AIEGMzZRsEB/gUOQMwAAOisAQy8QsEAAepA6AABDAIELOisAQy+BBzoAAEMAgQg3MkuwQH+BQZA3AAA/KABGLRCwQAB2kD8AAEYAgQY/KABGLYEGPwAARgCBBjgvOrBAf4FSkDgAAD8nAEQsDLBAAHqQPwAARACBBT8nAEQsgQY/AABEAIEIOzE4sEB/gVyQOwAAPiQAQSkNsEAAf5A+AABBAIEMPiQAQSmBET4AAEEAgRAzLkmwQH+BXJAzAAA6IgBDJYIoOgAAQwAbsEAAiQGQLDYpsEB/gW+QLAAAMywAOzIUsEAAeJAzAAA7AIENMywAOzKBBzMAADsAgQcvNlOwQH+BQ5AvAAA4LAA/MhCwQAB2kDgAAD8AgQY4LAA/MoEEOAAAPwCBBTM2XLBAf4E1kDMAADojAEMngUw6AABDAEVDJABGKXqwQABPkEMAAEYAREQlAEcrgUpEAABHAERCIwBGKIFLQgAARgBDQCMARCeBSEAAAEQAQz8pAEQpAEctI7BAf4FHQAAckD8AAEQAAEcAGbBAf4FpQAArQH+BUUAAMkB/gWRAACxAf4FeQAAoQH+BTpAzLAA9LABDMgOwQAAxQH+BT5AzAAA9AABDAAewQAAoQH+BaEAALkB/gVpAADRAf4FRQAAmQH+Ba0AAJUB/gVaQLCIAMyIAOyIARCULsEAAJkB/gWKQLAAAMwAAOwAARAAOsEAAJ0B/gXpAADBAf4FuQAAyQH+CBUAAMkB/giZAADhAf4IVQACGZpBEKYESRAAAQyuBEkMAAEIsbUIAJEEtbUEAJEAtbEAAJD8ubD8AJD4vaz4AJD0xcD0Agl07LAA/MYFpOwAAPwBONiwAPywAQjGBaTYAAD8AAEIAgw86KgBALoF4OgAAQABSNioAOioAQi6CCTYAADoAAEIAXC8ygW8vAE82KQA/LYEbNgAAPwCBXkcpghtHAABGLGpGACNFLWlFACNELWlEACJDLmlDACNCL2hCACJBMW1BAIJbPywAQjGBaT8AAEIATjosAEIsAEYxgWk6AABCAABGAIMMPioARC6BdT4AAEQAUToqAD4qAEYuggQ6AAA+AABGAFozMoF6MwBUOikAQi2BGjoAAEIAgVpLKYENSwAASimBDUoAAEksakkAI0gtaUgAI0ctaUcAI0YuaEYAI0UvaEUAI0QxbUQAglpCLABGMYFqQgAARgBNPSwARiwASTGBaj0AAEYAAEkAgwZBKgBHLoFvQQAARwBRPSoAQSoASS6CBz0AAEEAAEkAaUI3gjNCAABOLABSMW1OAABSACVQLABTMW1QAABTACNSLQBVNIFTUgAAVQBHOzeCKTsAAEcsAFAxbUcAAFAAJEksAFIxbUkAAFIAJEstAFMzgVdLAABTAEs9N4IoPQAARiwATjFsRgAATgAkRywAUDFrRwAAUAAkSS0AUjSBVUkAAFIASj03giE9AABELABNMWtEAABNACNGLABOMWtGAABOACRHLQBQM4FaRwAAUABJQjUASTUAUjuCF0IAAEkAAFIAhjxAKRhQOYILQAAAUAAAPy0YTjiCKD8AAE4AAD0sAEw2gkE9AABMAABXN4FlVwBMVTeBZVUASEQlAFQ7gVpUAElEAABSN4FcUgBLVDaBaVQAUkknAFUzgV9VAEpJAABYL4EkWACGBz8pAE45gi0/AABOAAA9KQBMOII2PQAATAAAOywASzaCPDsAAEsAAFU3gWNVAEtTN4FjUwBIQiUAUjuBW1IASkIAAFA3gWBQAExSNoFsUgBTRycAUzOBYVMATEcAAFcvgSBXAIYHPygAQygASy2CQT8AAEMAAEsAAEElAEQlAEorglFBAABEAABKAABDIwBGIwBJJ4IzQwAARgAASQCEW0QrAEcrAEwvgilEAABHAABMAIQSPydNTzGCNj8AAE8AhwI/KABDKABLLYJAPwAAQwAASwAAQSUARCUASiuCUUEAAEQAAEoAAEMjAEYjAEkngjNDAABGAABJAIRdRCsARysATC+CKkQAAEcAAEwAhGA/IwBGIwBPJ4IzPwAARgAATwCEVzgrAEcvgiU4AABHAIRcMycAQyeCKzMAAEMAhE0sPwA7P4IqLAAAOwCkAispSDopSD0zgh4rAAA6AAA9AJdisEB/jRlAAElAf4xsQABlQH+dCJBLMIIXSwBeVzMZsEAAgiuQVwCCUlUwgW9VAFBEHgBTMoF5UwBURAAAUyOBbFMAT1IrgXFSAFBHKABQKIFxUABRRwAATxqBbU8ATlApgXNQAFFPKABSMj+wQH+CCZBPAABSAABLHIF6SwBTSyUXsEAAgVuQSwBQQyoARioATCqBf0wAVkMAAEYAAEsjgXBLAFBJHYFoSQBNRB0ARyw9sEB/gTGQRAAARwBPRCMARyOBZ0QAAEcATUIbAEYpErBAAIFekEIAAEYAUEAlAEQlgXRAAABEAFJDHIIEQwBWRB2CD0QAWkMaAEYmOrBAf4InkEMAAEYAAD8kgks/ABKwQACBWJA/KE0/AABLMoFuSwBPSy6BZ0sATUktgWZJAE04KgBHNoFiRwBLOAAARzKBWkcASEYzgWRGAEw7JQBENoFeRABJOwAAQzKBV0MAR0QzgWJEAEtDLABGO4InQwAARgAAPzaBVj8ASD82gWA/AEs7LQBELYFVOwAARABHPCwAQiuBVjwAAEIARz0lAEAxgVU9AABAAEg/O4InPwCEWT80gi4/AIUeODRlsEB/b5A/KGk/AABHKGo4AABHAABQLoEnsEAAPJBQAIpUICwALDIqsEB/gXaQIAAALAAAMycAOycAPyyBDzMAADsAAD8AgRA4JwA7JwA/LAuwQAAuQH9TkDgAADsAAD8AgQwjKwAvLwqwQAAtQH+BaZAjAAAvAAAzJwA7JwA/LIERMwAAOwAAPwCBEDgnADsnAD8sFLBAACFAf1aQOAAAOwAAPwCBC7BAAACQJywAMzFIsEB/gVeQJwAAMwAANycAPycAQyyBWDcAAD8AAEMASDonAD8nAEMsBbBAAIFJkDoAAD8AAEMARSszS7BAf4FNQAAAkCsAAD0lAD8lAEYrgVE9AAA/AABGAEY6JQA/JQBGK4FPOgAAPwAARgBGLC81sEB/gWOQLAAAPyMARCiBUz8AAEQARjsjAD8oCbBAADRAf4EVkDsAAD8ARyguCrBAADVAf4FUkCgAADsiAD4lgU87AAA+AEQ6IgA+JQuwQAAvQH+BGpA6AAA+AEawQAAAkCcrWbBAf4FIkCcAADciADolgj03AAA6AABDIQBGJIIXQwAARgAATyUAUiuCHk8AAFIABrBAAIQmkCwrKLBAf4FnkCwAADkjAD8jAEIogUo5AAA/AABCAEQ8IwA/IwBCKAewQACBQZA8AAA/AABCAEMwK0ewQH+BR5AwAAA5IwA/IwBCKIFLOQAAPwAAQgBDPCMAPyMAQiiBTzwAAD8AAEIARDQrDrBAAD1Af4FAkDQAAEAgAEUkgX9FAAxAAAA8IwBFKAywQACBb5BFAAw8AAA9JwBFLFewQH+BKJBFAAw9AABCIgBFJYF+RQAMQgAAQCAARSSCCkAAAEUAAD8nAEQnAEcsCrBAAIF5kD8AAEQAAEcAiXIzKgA9KgBDLoFwMwAAPQAAQwCJVSwpO7BAf1OQLAAAMylWMwAAOClVOACCAUcpVUcAAEspVksAAFApVVAAgyCwQACCe5BEIWJEACFDJABGJGJDAABGACBCJQBFJWJCAABFACFBKQBEKWFBAABEACFALQBDLWZAAABDACIvL2YvACI/ImI/ACE2IAA7LF42AAA7ACA/ImQ/ACEvLGEvACA/ImE/ACAqLWEqACFAIWFAACA2IgA6LWE2AAA6ACBAJGRAACAqLl4qACBAJF5AAB8vL4EGLwAAPydgPwAfNidfNgAfLyVdLwAfKiRbKgAfIyRbIwCBO0chYEcAIEckAEokYEcAAEoAH0YlAEklYEYAAEkAIEUpAEgpYEUAAEgAIEQtAEctY0QAAEcAITMvYzMAIUIiYkIAITogAD8sXzoAAD8AIEIiY0IAITMsYTMAIUIiYUIAIC4tYS4AIEQhYUQAIToiAD4tYToAAD4AIEQkZEQAIC4uXi4AH0QkX0QAHzMvgQUzAABCJ2BCACA6J186AB8zJV0zAB8uJVsuAB8nJFsnAIE7SyFfSwAgSiQATSRgSgAATQAgSSUATCVgSQAATAAgSCkASylfSAAASwAgRy0ASi1kRwAASgAhNi9jNgAhRiJiRgAhPSAAQixfPQAAQgAfRiJkRgAhNixhNgAgRiJhRgAhMS1hMQAgRyFhRwAgPSIAQS1hPQAAQQAhRyRjRwAgMS5fMQAfRyReRwAgNi48sEB/gUSQNgAAPS1iPQAgRi1iRgAhTiteTgAfUilfUgATsEAADJAvKEOwQH+BPJAvAAA7K2A7ACBEKWBEACBLKV1LAB9QKF5QAB8xLRKwQAA8QH+BLpAxAAA6K2A6ACBCKV9CACBJKF5JAB9OJV1OAB89LxWwQABEQH+BIZA9AABNK19NACBEKV9EACA9KA2wQABOQH8EkD0AIEcnXkcAILBAAACQQi4ARi5ZsEB/gRpAABmQQgAARgAAKj0ANj1tKgAANgAkKkAANkBpKgAANgAiK0IAN0JkKwAANwAhK0YAN0ZiKwAANwAhLEcAOEdhLAAAOAAIsEB/GZAsRwA4R2EsAAA4AIIHREAAUEBXRAAAUAAdREAAUEBXRAAAUACCNLBAAACQSzYAUDZaUAAeUCtZUAAdSwAASSsAUCtZUAAeUCtZUAAeSQAASCsAUCtaUAAeUCtaUAAeSAAARisAUCtYUAAdUCtYUAAdRgAASCsAUCtWUAAcUCtWUAAdSAAASS4AUC6CFEkAAFAAACw9ADg9ZywAADgAIyxAADhAZywAADgAIitCADdCZSsAADcAIStGADdGYisAADcAISpHADZHQ7BAfx2QKgAANgAhKkcANkdgKgAANgCCCEJAAE5AV0IAAE4AHUJAAE5AV0IAAE4AgjFJNgBONhGwQABIkE4AHk4rWU4AHkkAAEcrAE4rWU4AHU4rWU4AHkcAAEYrAE4rW04AHk4rWk4AH0YAAEQrAE4rWE4AHU4rWE4AHUQAAEYrAE4rVk4AHU4rVU4AHUYAAEcuAE4ugXVHAABOAAApPwA1P2ApAAA1ACApQQA1QV0pAAA1AB8oQwA0Q2coAAA0ACIoRgA0Rl8oAAA0ACAnRwAzRziwQH8qkCcAADMAISdHADNHXScAADMAggc/QABLQFc/AABLAB0/QABLQFc/AABLAIIdsEAAAJA/MQBDMYELPwAAQwAMPzIAQzKBDT8AAEMAAEE0AEQ0gQRBAABEAAxBNgBENntBAABEAABCNwBFN3JCAABFAAxCNwBFN3xCAABFAABANgBDNm5AAABDAAxANgBDNnlAAABDAAA+NABBNGs+AABBAAw+NABBNHY+AABBAAA/M4FpPwAAIkYALkZ4IgAALgAoIkYALkZuIgAALgAlJkcAMkdnJgAAMgAiJkkAMkliJgAAMgAhJ00AM00/sEB/JZAnAAAzACEnTQAzTWAnAAAzAIIHP0cAS0dXPwAASwAdP0cAS0dXPwAASwCCHUM5AEs5ELBAAGqQQwAASwAoQzsASzt0QwAASwAnRD0ATT19RAAATQAlRD4ATT5pRAAATQAjRT8ATj9iRQAATgAhRUAATkBeRQAATgAgRkAAT0BfRgAATwAfRj8ATz9fRgAATwAfSj8ATT9dSgAATQAfSj4ATT5cSgAATQAfRj4ASz5aRgAASwAeRj4ASz5aRgAASwAeRD0ARz1YRAAARwAdRD0ARz1XRAAARwAcQj0ART1aQgAARQAeQj4ART5YQgAARQAdQz4ARj5ZQwAARgAeQz4ARj5ZQwAARgAdQD4AQz5ZQAAAQwAdQD0AQz1ZQAAAQwAdPj0AQT1ZPgAAQQAdPjwAQTxYPgAAQQAeOjwAPzxXOgAAPwAdOjsAPztXOgAAPwAdODsAOztVOAAAOwAdODsAOztUOAAAOwAcNjkAOTlYNgAAOQAdNj8AOT9VNgAAOQAcN0IAOkJXNwAAOgAdN0IAOkJWNwAAOgAdNEEAN0FXNAAANwAcNEAAN0BXNAAANwAcMkAANUBWMgAANQAdMj8ANT9WMgAANQAdLj8AMz9WLgAAMwAcLj4AMz5WLgAAMwAdLD0ALz1TLAAALwAcLD0ALz1ULAAALwAdKjkALTlaKgAALQAeKjsALTthKgAALQAhKz0ALj1eKwAALgAgKz4ALj5ZKwAALgAdK0AALkBZKwAALgAdK0EALkFYKwAALgAdJkMAL0NXJgAALwAdJkUAL0VWJgAALwAdJ0cALkeBYycAAC4ANrBAfzyQMlFxMgAOsEAAM0B/MJAzUXAzAAuwQAA1QH8wkDlRbzkAFrBAACpAfy+QOlFvOgAQsEAANEB/KpAyOQA+RW2wQAAAkDIAAD4ANLBAfzmQMzgAP0NsMwAAPwAPsEAALkB/LpA5RQBFRWo5AABFAA2wQAA2QH8nkDpGAEZGaToAAEYAD7BAACNAfzaQPkcASkdoPgAASgARsEAAOUB/HZA/SABLSGY/AABLAAywQAA8QH8dkEVIAFFIY0UAAFEAArBAAEBAfzGQRkgAUkhzRgAAUgAIsEAAMUB/M5BKTABWTG1KAABWAA+wQAAvQH8ukEtIAFdIbEsAAFcAELBAADxAfx6QSkwAVkxxSgAAVgAOsEAALUB/NZBLSABXSHFLAABXAA+wQAA3QH8pkEpIAFZIb0oAAFYABrBAACpAfz+QSUgAVUhwSQAAVQBuRkgAUkhuRgAAUgBuQ0kAT0lvQwAATwBuP0kAS0luPwAASwBvPUsASUtuPQAASQBuOkwARkxvOgAARgBuN00AQ01uNwAAQwBvM08AP09wMwAAPwBxMU8APU9yMQAAPQByLlAAOlBzLgAAOgBzK1EAN1F1KwAANwB1J1EAM1GBBicAADMAjjw/SA+wQABzkD8AFrBAf2mQS1B3SwCCcLBAAIFWkCA5ACxAG7BAf4FFkCAAACwAADM1ADs1AD87VDMAADsAAD8AHDM1ADs1AD87VDMAADsAAD8AHDg1ADs1AD87ELBAACtAf4EhQAAFkDgAADsAAD8AACNAAC9AP7BAf4EdkCMAAC8AADM1ADs1AD87BrBAAD9Afw2QMwAAOwAAPwAcMzUAOzUAPztSMwAAOwAAPwAcODUAOzUAPzsVsEAAKUB/gRtAAACQOAAAOwAAPwAAJzcAMz8/sEB/gR2QJwAAMwAANzUAPzUAQztTNwAAPwAAQwAcNzUAPzUAQztTNwAAPwAAQwAbOjUAPzUAQzsHsEAAPUB/gROQOgAAPwAAQwAAKzwANzwOsEAAMUB/gRmQKwAANwAAPS8APy8ARjYQsEAAL0B/EpA9AAA/AABGABs9LwA/LwBGNlE9AAA/AABGABs9LwA/LwBGNgiwQAAnQH+BKEAAAJA9AAA/AABGAAAsNgA4PkiwQH+BEZAsAAA4AAA7MQA/MQBENlE7AAA/AABEABs7MQA/MQBENlE7AAA/AABEABs7MQA/NgewQAA3QH+BF5A7AAA/AAAoOwuwQAA4QH+BFJAoAAA6MwA+OAuwQAA8QH8JkDoAAD4AGzozAD44UDoAAD4AGjozAD44CLBAADBAf4EbkDoAAD4AACc8B7BAACxAf4EnkCcAADcyADo3C7BAADBAfxqQNwAAOgAcNzIAOjdXNwAAOgAdNzQAOjQAPzkLsEAAUUB/gTeQNwAAOgAAPwAAQzQARjQASzkQsEAAgW+QQwAARgAASwCDeiBFACxMXrBAf4EXkCAAACwAADYyADkyAD83XDYAADkAAD8AHzYyADkyAD83XDYAADkAAD8AHjYyADkyAD83ErBAAFlAf4ENkDYAADkAAD8AACRHADBQDLBAAERAf4EekCQAADAAADk1AD81AEU8CLBAADdAfxuQOQAAPwAARQAdOTUAPzUARTxaOQAAPwAARQAdOTUAPzUARTwJsEAAN0B/gTRAAACQOQAAPwAARQAAJVIAMVJJsEB/gTaQJQAAMQAANCwAOSwAPTIIsEAAVZA0AAA5AAA9ACA0LAA5LAA9Ml00AAA5AAA9ACAzLwA5LwA9NlwzAAA5AAA9AB8zLwA5LwA9Nl0zAAA5AAA9AB4xMgA5MgA9N1wxAAA5AAA9AB4xMgA5MgA9N1sxAAA5AAA9AB4zLwA5LwA9NlszAAA5AAA9AB4zLwA5LwA9NlozAAA5AAA9AB40LQA5LQA9M1s0AAA5AAA9AB40LQA5LQA9M1o0AAA5AAA9AB4zKQA4KQA7LYEGMwAAOAAAOwAAMi4APi54MgAAPgAAMS8APS94MQAAPQAAMDEAPDF4MAAAPAAALzIAOzJ4LwAAOwAALjMAOjN4LgAAOgAALTYAOTZ4LQAAOQAALDYAODZ4LAAAOAAAKzcANzd2KwAANwAAKjgANjh3KgAANgAAKTkANTl2KQAANQAAKDsANDt2KAAANAAAJzgAKzgALjgAMzhJsEB/LJAnAAArAAAuAAAzAAAmPgAyPnQmAAAyAAAlPwAxP3QlAAAxAAAkQAAwQHIkAAAwAAAjQQAvQXIjAAAvAAAiQgAuQnMiAAAuAAAhRQAtRXUhAAAtAAAgRgAsRnkgAAAsAAAfQwArQ3wfAAArAAAeQwAqQ38eAAAqAAAcRQAoRYEEHAAAKAAAG0cAJ0eBBRsAACcADLBAAACQID0ALFEysEB/gU9AAAOQIAAALAAAJ0MAM087sEB/QpAnAAAzAAAsQwA4T34sAAA4AAAzPwA/S3iwQAA8kDMAAD8APCBKACxZNbBAf4E3kCAAACwAACdEADNQBLBAADFAf0KQJwAAMwAALEQAOFB3LAAAOAAAM0AAP00fsEAAgQ+QMwAAPwA6IEoALFkssEB/gT6QIAAALAAAJ0MAM08SsEAAO0B/KZAnAAAzAAAsQwA4T3UsAAA4AAAzPQA/SROwQACBG5AzAAA/ADogSgAsWTqwQH+BMpAgAAAsAAAnRAAzUAuwQAA7QH8xkCcAADMAACxEADhQdywAADgAADNCAD9OEbBAAIEfkDMAAD8APSA+ACxZMbBAf4E5kCAAACwAACc4ADNPC7BAAC5Af0CQJwAAMwAALDgAOE94LAAAOAAAMzcAP01bsEAAV5AzAAA/ADwgPgAsWSmwQH+BQZAgAAAsAAAnOQAzUA6wQAAqQH89kCcAADMAACw5ADhQdSwAADgAADM3AD9NDrBAAIEgkDMAAD8AOiBKACxZJrBAf4FCkCAAACwAACdDADNPCrBAACJAf0mQJwAAMwAALEMAOE91LAAAOAAAM0IAP04SsEAAgRyQMwAAPwA6IEoALFk6sEB/gS2QIAAALAAAJ0QAM1EUsEAANEB/LZAnAAAzAAAsRAA4UXUsAAA4AAAzQgA/ThGwQACBHZAzAAA/ADsgSgAsWVmwQH+BEZAgAAAsAAAnRAAzUQ+wQABSQH8ekCcAADMAACxEADhRfiwAADgAAC9KADNKADtYgWUzAAWwQAAHkC8AADsAAC5FADNFADpSaDMADC4AADoAAC9FADNFADtSbzMADC8AADsAADFKADNKAD1YR7BAf4EdkDMADDEAAD0AAC9EADNEADtRCLBAAEpAfxaQMwAMLwAAOwAALkQAM0QAOlFwMwAMsEAAAJAuAAA6AAAvSgAzSgA7WFawQH8XkDMADC8AADsAAC5GADNGADpTcTMADC4AADoAACxGADNGADhTE7BAAH5Af2aQLAAAMwAAOAAbIFgAJ1gALGiBQCAAACcAACwAMbBAAA+QLkUAM0UAOlJxMwAMLgAAOgAAL0UAM0UAO1J6MwAMLwAAOwAAMUoAM0oAPVhCsEB/gSyQMwAMMQAAPQAAL0QAM0QAO1EJsEAAVEB/EZAzAAwvAAA7AAAuRAAzRAA6UXgzAAywQAAAkC4AADoAAC9KADNKADtYVLBAfyGQMwAMLwAAOwAALkYAM0YAOlN0MwAMLgAAOgAALEYAM0YAOFMTsEAAQkB/gRiQLAAAMwAAOAAaIFgAJ1gALGiBMSAAACcAACwAOy9KADNKADtYFLBAAEhAfwiQMwAMLwAAOwAALkYAM0YAOlNrMwAMLgAAOgAALEYAM0YAOEYQsEAAR0B/gQeQLAAAMwAAOAAYIFgAJ1gALGiBMSAAACcAACwAOrBAAACQL0oAM0oAO1g1sEB/L5AzAAwvAAA7AAAuRgAzRgA6U2ozAAwuAAA6AAAsRgAzRgA4UwqwQABEQH+BC5AsAAAzAAA4ABkgWgAnWgAsaoEuIAAAJwAALAA6L0oAM0oAO1gPsEAAU5AzAAwvAAA7AAAuRgAzRgA6UwewQH9mkDMADC4AADoAACxGADNGADhTEbBAAE5Af4EBkCwAADMAADgAHSBaACdaACxqg3MsAAwgAAAnAAAsPQAzPQA4SYEXLAAAMwAAOAAQOEAAP0AARE2BFzgAAD8AAEQAEUREAEtQAFBQgRdEAABLAABQABE4RgA/RgBEU4EWOAAAPwAARAARLEUAM0UAOFKBFSwAADMAADgAEiBJACdJACxWgW0gAAAnAAAsAINYLFAAM1AAOF6BcywAADMAADgAg2Y7UwA/UwBEUwBHY4sxOwAAPwAARAAARwCCDrBAAAD/LwA=' },
  { id: 'fantaisie', title: '幻想即興曲', composer: 'ショパン', theme: 'aurora', dur: 270,
    midi: 'TVRoZAAAAAYAAQACAfRNVHJrAAAnMa0RkEQlWEQAAEUpWEUAAEQmWUQAAEMnWUMAAEQoWEQAAEkqWUkAAEwrWUwAAEstWEsAAEkrWEkAAEstWEsAAEkrWUkAAEgsWEgAAEkuWEkAAEwxWUwAAFAvaFAAZUQtWUQAAEUxWEUAAEQtWEQAAEMuWUMAAEQwWEQAAEkyV0kAAEwzWUwAAEs2WUsAAEkzWUkAAEs1WEsAAEkzWEkAAEg0WUgAAEk2WUkAAEw5WUwAAFA3aFAAZUU3W0UAAEk3WUkAAEs6WksAAE49WU4AAFFAWlEAAFVDWFUAAFdGWVcAAF9KWF8AAF1IV10AAFxHWFwAAFpGWVoAAFhFWFgAAFdEWFcAAFpDWFoAAFVCWFUAAFREWFQAAFc/WFcAAFE/WVEAAFA/WFAAAE48WE4AAFE6V1EAAEw2WEwAAEs2WEsAAE41WE4AAEkwWUkAAEgwWEgAAEsvWksAAEUtW0UAAEQqXUQAAEcqX0cAAEUpgUtFAABEJVdEAABFKVhFAABEJlpEAABDJ1lDAABEKFlEAABJKlhJAABMK1hMAABLLVlLAABJK1lJAABLLVlLAABJK1hJAABILFhIAABJLllJAABMMVlMAABQL2pQAGVELVlEAABGMVhGAABELVlEAABDLllDAABEMFhEAABJMllJAABMM1lMAABLNllLAABJM1lJAABLNVhLAABJM1hJAABINFlIAABJNllJAABMOVlMAABQN2pQAABLQGRLAABMOltMAABLPVlLAABKMlpKAABLOFlLAABTRFlTAABSPllSAABQQVlQAABPRVhPAABYSVhYAABXSFhXAABVSFlVAABTS1dTAABSRVlSAABQRFhQAABPRFlPAABSSFhSAABQRlhQAABTQFhTAABKOVhKAABMQVlMAABLOVdLAABQP1dQAABGOVhGAABJPVhJAABHO1hHAABLOllLAABDOFpDAABGPFtGAABEM15EAABDN2FDAABEMllEAAxESGlEAABQOmhQAABIO2dIAABJO2ZJAABCR2ZCAABOPGVOAABIPGVIAABJPWRJAABBS2VBAABNPmVNAABIP2VIAABJP2VJAABCSmVCAABOQWZOAABIQGdIAABJQGhJAAA9TWg9AABJQWRJAABCQWVCAABFQWVFAAA/S2U/AABLQWVLAABCQWVCAABFQWRFAABAT2VAAABMQmVMAABEQmVEAABHQmZHAABETWZEAABQQ2ZQAABHQmhHAABMQWhMAABEUWVEAABQQWZQAABIQWVIAABJQWVJAABCTmZCAABOQWVOAABIQWVIAABJQWRJAABBT2VBAABNQmVNAABIQmVIAABJQmVJAABCTWVCAABOQ2ZOAABIQmdIAABJQWhJAABBUWdBAABNQWdNAABHQWdHAABLQWdLAABCTmlCAABOQWtOAABHQW5HAABLQXNLAABFT2lFAABRQmpRAABHQmpHAABMQmxMAABETWtEAABQQ21QAABHQmxHAABMQW1MAABENGVEAABQOWZQAABIL2VIAABJL2VJAABCMWZCAABONmVOAABIMGVIAABJMGRJAABBM2VBAABNOGVNAABIMmVIAABJMmVJAABCNWVCAABOOmZOAABIM2dIAABJM2hJAAA9N2c9AABJPGVJAABCNGVCAABFNWVFAAA/N2U/AABLPmVLAABCNmVCAABFNmRFAABAOWVAAABMQWVMAABEOGVEAABHOGZHAABEPGZEAABQRGZQAABHOWhHAABMOmdMAABEPmZEAABQRGZQAABIO2ZIAABJO2ZJAABCPmVCAABORmVOAABIPWRIAABJPWVJAABLQGRLAABXSWVXAABOPmVOAABRPmZRAABJQmZJAABVSmZVAABOPmhOAABRPmdRAABJQGdJAABVSWZVAABLPWZLAABOPWZOAABIQGVIAABUR2VUAABLPGVLAABOO2VOAABIPGRIAABURWVUAABLOmVLAABOOmVOAABIPWZIAABURGVUAABLOWdLAABOOGZOAABIOWdIAABUQWZUAABLN2ZLAABON2ZOAABHOmVHAABTQGZTAABLNWRLAABONWVOAABHNmRHAABTPmVTAABLNGVLAABONGVOAABGNmZGAABSPGZSAABLMmZLAABOMmZOAABGN2dGAAVSMWJLMAVSAGFLAABOMGVOAABFNWZFAAVRMGBLLwVRAGBLAABOL2VOAABFNGRFAABRMWRRAABLLWVLAABOLWVOAABFM2dFAABRL2dRAABLLGpLAABOLGxOAABING1IAAVUL2ZLLgZUAGZLAABOLmtOAABHMWpHAABTLGlTAABLLGlLAABOLGlOAABHMGhHAABTLWlTAABLKmpLAABOKmpOAABGL2pGAABSK2xSAABLKGxLAABOKG1OAABGLm5GAABSKm5SAABLKW1LAABOKWxOAABFLG1FAABRKGtRAABLKGxLAABOJ2tOAABFK2tFAABRKG1RAABLJW9LAABOJXFOAABEKnNEAABQJnVQAABLJHdLAABOI3pOAGZEJVhEAABFKVhFAABEJlhEAABDJ1hDAABEKFhEAABJKldJAABMK1lMAABLLVdLAABJK1hJAABLLVhLAABJK1hJAABILFhIAABJLllJAABMMVhMAABQL21QAGVELVlEAABFMVhFAABELVhEAABDLllDAABEMFlEAABJMlhJAABMM1hMAABLNlhLAABJM1lJAABLNVhLAABJM1hJAABINFhIAABJNlhJAABMOVhMAABQN2xQAGVFOFpFAABJOVpJAABLO1lLAABOPVlOAABRQlpRAABVRVlVAABXR1hXAABfSVhfAABdR1ldAABcR1hcAABaRlhaAABYRVlYAABXRFlXAABaQ1haAABVQ1lVAABURFhUAABXQFhXAABRQVhRAABQQVhQAABOQFhOAABRPllRAABMO1hMAABLO1hLAABOO1lOAABJN1hJAABIN1lIAABLN1lLAABFNlxFAABEM11EAABHM19HAABFMoFGRQAARC9ZRAAARTNXRQAARC9ZRAAAQzBYQwAARDFYRAAASTNYSQAATDRZTAAASzZYSwAASTNYSQAASzVZSwAASTNYSQAASDNZSAAASTVYSQAATDlZTAAAUDZvUAAATDRdTAAASzBYSwAATDRYTAAASzBZSwAASjFYSgAASzJYSwAATjVZTgAAUTZZUQAATjhYTgAATTZYTQAATjhYTgAATTZZTQAATDZXTAAATThZTQAAUDtYUAAAVTlyVQBdSTJZSQAASjdYSgAASTNYSQAASDRZSAAASTVYSQAATjhYTgAAUTlZUQAATjtYTgAATThYTQAATjtZTgAATTlXTQAATDlYTAAATTtZTQAAUD9YUAAAVTtuVQAAUDpdUAAATjVZTgAAUDpYUAAATjZYTgAATTdYTQAATjhYTgAAUTtYUQAAVTxYVQAAUT9YUQAAUDtZUAAAUT5YUQAAUDxYUAAATzxYTwAAUD5YUAAAVEJZVAAAVz93VwAAUEVbUAAAUUBbUQAAUENZUAAATzpaTwAAUD5ZUAAAWEdaWAAAV0dYVwAAVkZZVgAAVUVZVQAAVEVYVAAAU0RZUwAAUkNZUgAAUUNZUQAAUEJaUAAAT0FZTwAATkBaTgAATEVbTAAATkBaTgAATENaTAAASzpZSwAATD5ZTAAAWEdaWAAAV0dZVwAAVkZYVgAAVUZYVQAAVEdZVAAAU0dYUwAAUkhaUgAAUUlZUQAAUEpbUAAAT0tcTwAATkxcTgAAUEwuUACBClxVXVwAAFtVXFsAAFpUWloAAFlUWVkAAFhTWVgAAFdTWlcAAFZSWVYAAFVRWlUAAFRRWlQAAFNQWVMAAFJQWlIAAFFPWlEAAFBPWlAAAE9OWk8AAE5NWk4AAE1NWk0AAExNW0wAAEtNWksAAEpNWkoAAElNWkkAAEhNWkgAAEdNWkcAAEZNW0YAAEVOWkUAAERQWkQAAENSWkMAAEJVW0IAAEBXW0AAAD9aXT8AAD1cXT0AADheYzgAgihdWmNdAABcUWFcAABkTWJkAABYTWJYAABaWmFaAABYTWFYAABhTWFhAABVTWFVAABXWWBXAABVTWFVAABcTWBcAABQTWBQAABRWV9RAABQTV5QAABYTV9YAABMTV5MAABOWF9OAABMTV9MAABVTV5VAABJTV9JAABLWV5LAABJTV9JAABQTV9QAABETV5EAABFWl9FAABETV5EAABMTV9MAABATV5AAABCWGJCAABATWJAAABJTWFJAAA9TWI9AAA/WV8/AAA9TWA9AABETV9EAAA4TWA4AAA/WWE/AAA9TWE9AABETWBEAAA4TWE4AAA/WWE/AAA9TWE9AABFTWFFAAA5TWA5AAA/WWI/AAA9S2I9AABESmJEAAA4SWM4AAA/U2M/AAA9R2M9AABDR2RDAAA3RmQ3AAA/T2Y/AAA9RGg9AABEQ2tEAAA4Qmw4AAA/S3A/AAA8P3U8AABEP3pEAAA4PoEAOACqEEQtimlEAABGKlVGAABIKlRIAABGLoE7RgAARC2CUkQAAEktglJJAABLMIJnSwAATTOKbE0AAFA4hStEMYU2RAAAUAAATjWFQk4AAE0zhTpNAABLMYUzSwAATTOEG00AAEkvgWpJAABEMIstRAAARjCWGEYAAEcqVUcAAEkqVEkAAEcugTtHAABGLYJbRgAASy2CW0sAAE0wgmdNAABOM4U2TgAATTKFN00AAEszhSpLAABNMYU3TQAASTCII0kAAEgxYUgAAEktYEkAAEstYUsAAEktYUkAAE0yiDxNAABLMYMkSwAMSy+XAEsAAEQtixhEAABGKlRGAABIKlVIAABGLoE7RgAARC2CV0QAAEktgldJAABLMIJnSwAATTOKbE0AAFA4hStEMYU2RAAAUAAATjWFQk4AAE0zhTpNAABLMYJaSwAATS9hTQAASy9hSwAASS9iSQAASy9hSwAATTOENk0AAEkvgW5JAABEMIsbRAAARjCWGUYAAEcqVEcAAEkqVEkAAEcugTxHAABGLYJWRgAASy2CV0sAAE0wgmdNAABOM4U3TgAATTKFNk0AAEszhStLAABNMYU2TQAASTCII0kAAEMxZEMAAEQtZEQAAEYtZEYAAEQtZEQAAE0yiFdNAABLMYMnSwAMSzSLJksAAEk0hV1JAIJ1UDyCY1AAAERBiy1EAABGQVlGAABIO1lIAABGPFpGAABIO1lIAABGODtGAABIODxIAABGODtGAABFPoEzRQAARkCEH0YAAEg+gTpIAABEQoJfRACCX1RChx5UAABSP4FMUgAAUD6BTFAAAEw9gUxMAABJO4FNSQAARjqCT0YAAFA3gTRQAAA/QopTPwAASDtbSAAARkCEF0YAAEU5gTNFAABGQIQfRgAASz6BOksAAERBhT5EAIVIRieFa0YAAEksgXVJAABIJ4F6SAAARieBfkYAAEQriwFEAABGLkZGAABIKkdIAABGKkVGAABILEZIAABGKkRGAABEKYJXRAAASS2CV0kAAEswgmdLAABNM4ptTQAAUDiFKkQxhTdEAABQAABONYVCTgAATTOFOk0AAEsxgllLAABNL1ZNAABLL1dLAABJL1ZJAABLL1ZLAABNM4JZTQAASS+CakkAAEQwixtEAABGMJYYRgAARy1HRwAASSpHSQAARylHRwAASSpGSQAFRypARi0GRwCCUUYAAEstgldLAABNMIJnTQAATjOFNk4AAE0yhTZNAABLM4UrSwAATTGFNk0AAEkwiCNJAABDMWFDAABELWFEAABGLWFGAABELWBEAABNMog2TQAASzGDEksADEs0iyZLAABJNIVdSQCCdVA8gmNQAABEQYstRAAARkFWRgAASDtUSAAARjxURgAASDtSSAAARjg+RgAASDg+SAAARjg+RgAART6BMUUAAEZAhBtGAABIPoE6SAAAREKCX0QAgl9UQoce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K1lMAABLLVhLAABJK1hJAABLLVhLAABJK1lJAABILFlIAABJLlhJAABMMllMAABQMG9QAABMLl1MAABLK1lLAABML1hMAABLK1hLAABKLVhKAABLLllLAABOMVhOAABRMlhRAABONVhOAABNM1lNAABONVhOAABNM1hNAABMNFlMAABNNlhNAABQOVhQAABVOHJVAF5JMllJAABKN1hKAABJM1hJAABINFlIAABJNVlJAABOOFhOAABROVhRAABOO1hOAABNOFlNAABOO1hOAABNOVhNAABMOVhMAABNO1lNAABQP1hQAABVO25VAABQOl5QAABONVdOAABQOlhQAABONllOAABNN1lNAABOOFlOAABRO1hRAABVPFlVAABRP1lRAABQO1hQAABRPldRAABQPFhQAABPPFlPAABQPlhQAABUQlhUAABXP3dXAABQRVxQAABRQFtRAABQQ1pQAABPOllPAABQPlpQAABYR1lYAABXR1lXAABWRllWAABVRVlVAABURVlUAABTRFlTAABSQ1lSAABRQ1lRAABQQllQAABPQVpPAABOQFpOAABMRVtMAABOQFpOAABMQ1pMAABLOllLAABMPlpMAABYR1lYAABXR1pXAABWRlhWAABVRllVAABUR1hUAABTR1lTAABSSFlSAABRSVpRAABQSltQAABPS1xPAABOTFxOAABQTC5QAIELXFVdXAAAW1VcWwAAWlRaWgAAWVRZWQAAWFNaWAAAV1NZVwAAVlJaVgAAVVFaVQAAVFFaVAAAU1BZUwAAUlBaUgAAUU9aUQAAUE9bUAAAT05aTwAATk1aTgAATU1aTQAATE1bTAAAS01aSwAASk1aSgAASU1bSQAASE1aSAAAR01aRwAARk1bRgAARVBaRQAARFNaRAAAQ1VbQwAAQldaQgAAQFlcQAAAP1xdPwAAPV5dPQAAOGBjOACCKV1aY10AAFxRYlwAAGRNYWQAAFhNYlgAAFpaYloAAFhNYVgAAGFNYWEAAFVNYVUAAFdZYVcAAFVNYFUAAFxNYVwAAFBNYFAAAFFZX1EAAFBNXlAAAFhNX1gAAExNX0wAAE5YXk4AAExNX0wAAFVNX1UAAElNX0kAAEtZXksAAElNX0kAAFBNX1AAAERNX0QAAEVaXkUAAERNX0QAAExNX0wAAEBNX0AAAEJYYUIAAEBNYkAAAElNYkkAAD1NYj0AAD9ZXz8AAD1NYD0AAERNX0QAADhNYDgAAD9ZYT8AAD1NYT0AAERNYUQAADhNYTgAAD9ZYj8AAD1NYT0AAEVNYUUAADlNYDkAAD9ZYj8AAD1LYj0AAERKYkQAADhJYzgAAD9TYz8AAD1HZD0AAENHZEMAADdGZDcAAD9PZj8AAD1EaT0AAERDakQAADhCbTgAAD9LcD8AADw/dTwAAEQ/ekQAADg+gQA4AAA/SWE/AAA9QWE9AABEQWJEAAA4QWE4AABFRV9FAABEQWBEAABMU19MAABAQGBAAABFRl9FAABEQl9EAABMU19MAABAPGBAAABFRGFFAABEPmJEAABLT2FLAAA/R2I/AABFRGBFAABEQl9EAABLU2BLAABAPF9AAABFRGJFAABEPmFEAABJT2JJAAA9R2E9AABANl9AAAA/MV8/AABEPmBEAAA4LV84AABAM2FAAAA/LmI/AABEO2FEAAA4NWI4AAA/NmI/AAA9MWM9AABEPmJEAAA4LWM4AABFQ2BFAABEQV9EAABMU19MAABAQGBAAABFRF9FAABEQmBEAABMU19MAABAPF9AAABFQWJFAABEPmJEAABLT2FLAAA/QmI/AABFQmBFAABEQl9EAABLU2BLAABAPF9AAABFQ2JFAABEPmFEAABJT2JJAAA9R2E9AABANl9AAAA/MV8/AABEPl9EAAA4LWA4AABAM2FAAAA/LmI/AABEO2FEAAA4NWI4AAA/NmE/AAA9MWE9AABEPmFEAAA4LWA4AABFN2BFAABEMGBEAABMPl9MAABAMF9AAABCNmBCAABAMV9AAABJPmBJAAA9LV89AABFM2JFAABELmFEAABMO2JMAABANWFAAAA/NmE/AAA9MWE9AABEPmFEAAA4LWE4AABFN2BFAABEMF9EAABMPmBMAABAMF9AAABCNl9CAABAMWBAAABJPl9JAAA9LWA9AABFM2FFAABELmJEAABMO2FMAABANWJAAABCNmJCAABAMWJAAABJPWJJAAA9LGI9AABFNWBFAABELl9EAABJPGBJAAA9Ll89AABCM2BCAABALl9AAABJOmBJAAA9Kl89AABFL2JFAABEKmFEAABJNmJJAAA9MGI9AABCMGFCAABALGJAAABJN2JJAAA9KGE9AABFMGBFAABEKWBEAABJNV9JAAA9KWA9AABCLV9CAABAKWBAAABJNF9JAAA9JWA9AABFKmFFAABEJWJEAABJMGFJAAA9KmI9AAA/K2I/AAA9J2I9AABEMWJEAAA4JGI4AAA/LGE/AAA9JmA9AABEMWBEAAA4JmE4AAA/K2A/AAA9J2E9AABEMWBEAAA4JGE4AAA/KGM/AAA9JGM9AABEL2REAAA4KmM4AAA/K2I/AAA9J2I9AABEMGFEAAA4I2I4AAA/KmA/AAA9JGE9AABELmBEAAA4I2E4AAA/J2A/AAA9I2E9AABELGBEAAA4IGE4AAA/I2I/AAA9H2Q9AABEKGVEAAA4JGc4AAA/JGE/AAA9IWE9AABEKWFEAAA4HmE4AAA/JV8/AAA9IGA9AABEKV9EAAA4IGA4AAA/JF8/AAA9IV89AABEKWBEAAA4Hl84AAA/ImI/AAA9HmE9AABEJ2JEAAA4I2E4AAA/JGE/AAA9IWE9AABEKWFEAAA4HmE4AAA/JWA/AAA9IF89AABEKWBEAAA4IF84AAA/JGA/AAA9IV89AABEKV9EAAA4HmA4AAA/ImE/AAA9HmI9AABEJ2FEAAA4I2I4AAA/JGE/AAA9IWE9AABEKWFEAAA4HmE4AAA/JV8/AAA9IGA9AABEKV9EAAA4IGA4AAA/JF8/AAA9IV89AABEKWBEAAA4Hl84AAA/ImI/AAA9HmE9AABEJ2JEAAA4I1U4AAw/JGE/AAA9IWE9AABEKWFEAAA4HmE4AAA/JWA/AAA9IF89AABEKWBEAAA4IF84AAA/JGA/AAA9IV89AABEKV9EAAA4HmA4AAA/ImE/AAA9HmI9AABEJ2FEAAA4I2I4AAA/JGE/AAA9IWE9AABEKWFEAAA4HmE4AAA/JV8/AAA9IGA9AABEKV9EAAA4IGA4AAA/JF8/AAA9IV89AABEKWBEAAA4Hl84AAA/ImI/AAA9HmE9AABEJ2JEAAA4I2E4AAA/JGE/AAA9IWE9AABEKWFEAAA4HmE4AAA/JWA/AAA9IF89AABEKWBEAAA4IF84AAA/JGE/AAA9IWE9AABEKWBEAAA4HmE4AAA/ImU/AAA9HmU9AABEJ2REAAA4I2U4AAA/JGg/AAA9HWk9AABEI2hEAAA1JWk1AAA/LGY/AAA9HGY9AABEJGdEAAA1JWc1AAA/K2c/AAA9HWY9AABEJWdEAAA1JWc1AAA/LWk/AAA9G2k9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' },
  { id: 'nocturne', title: 'ノクターン 第2番', composer: 'ショパン', theme: 'moon', dur: 247,
    midi: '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' },
  { id: 'liebestraum', title: '愛の夢 第3番', composer: 'リスト', theme: 'sakura', dur: 243,
    midi: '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ZDxzYQAAZAAAXjsAYztzXgAAYwAAXDkAYTlzXAAAYQAAWzkAXjlyWwAAXgAAWDcAXDdzWAAAXAAAVzYAWzZyVwAAWwAAWDUAXDVyWAAAXAAAVzQAWzRxVwAAWwAAVTMAWDNyVQAAWAAAUjIAVzJxUgAAVwAAUDEAVTFxUAAAVQAATzAAUjBxTwAAUgAAUC8AVS9yUAAAVQAATy4AUi5yTwAAUgAATC0AUC1yTAAAUAAASywATyx0SwAATwAASSsATCt0SQAATAAARioASyp0RgAASwAASSkATCl1SQAATAAARigASyh2RgAASwAARCcASSd3RAAASQAAQyYARiZ3QwAARgAARCkASSl4RAAASQAAQyoARip5QwAARgAARCsASSt5RAAASQAAQywARix6QwAARgAARC4ASS57RAAASQAAQzAARjB7QwAARgAARDMASTN6RAAASQAAQzUARjV5QwAARgAARDcASTd4RAAASQAAQzkARjl3QwAARgAARDwASTx3RAAASQAAQz4ARj52QwAARgAAREEASUF1RAAASQAAQ0AARkB0QwAARgAARD0AST10RAAASQAAQzoARjpzQwAARgAARDcASTdzRAAASQAAQzUARjV0QwAARgAARDAASTB1RAAASQAAQywARix1QwAARgAARCkASSl2RAAASQAAQyUARiV3QwAARgAARCIASSJ7RAAASQAAQx4ARh59QwAARgCKKEoug1VKAABLNIFzPxuBTj8AAEIggTNCAABHHIE5RwAAQhuBPkIAAD8bgT1LAAw/AABLNIFoPx2BUT8AAEIggTpCAABHHYExRwAAQhyBQUIAAD8dgT9LAAw/AABLNoFqPyCBSz8AAEMmgT1DAABJIIE4SQAAQx6BMkMAAD8egUs/AABLAIFkPyCBPT8AAEMjgTVDAABJIIE2SQAAQxwASzSBRkMAAD8hgUJLAAw/AABLOIFkPyOBRT8AAEIlgTVCAABJIoEtSwAMSQAAQh8ASzKBPkIAAD8jgUY/AABLAABMN4FjPyaBPj8AAEIqgTpCAABIJYE4SAAATAAAQiEASzGBQEIAAD8hgU9LAAw/AABLOIFgPx6BST8AAEEigT1BAABHIYE8RwAAQR+BOUEAAD8fgU0/AABLAABELoFhOxiBSTsAAEQAAD0egUM9AABBGIFDQQAAPR8ARC6BWD0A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' },
  { id: 'moonlight', title: '月光 第1楽章', composer: 'ベートーヴェン', theme: 'aurora', dur: 362,
    midi: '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' },
  { id: 'turca', title: 'トルコ行進曲', composer: 'モーツァルト', theme: 'prism', dur: 189,
    midi: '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SzpkSwAATDpoTAAAU0ZkUwAAUT9kUQAAUD9kUAAAUT9kUQAAU0dnUwAAUUBoUQAAUEBnUAAAUUCBAFEAAFRMgytUAABRPmdRAGdTPmtTAGtURmVUAGZTPmVTAGVRPmhRAGdQPmtQAGtRR2ZRAGVMQGVMAGlNQGhNAGVKQGxKAGxISoMbSAAAR0A2RwAASDk3SAAARzk2RwAASDk2SAAARzkERwAiSDklSAAARzkoRwAARUBDRQAARzlLRwAARUGDO0UAHkVSZ0UAAFFPaFEAAEdTbEcAAFNQbFMAAElZZkkAAFVUZlUAgVNFVWdFAABRSWhRAABHVGlHAABTSGpTAABJWmZJAABVS2ZVAABHVGdHAABTSWdTAABFV2ZFAABRSmdRAABEU3BEAABQTHBQAABCWGdCAABOS2ZOAABEU2lEAABQRWlQAABFT2xFAABRR2xRAABHUXBHAABTSXBTAABEVmpEAABQSWtQAABAUXFAAABMSHJMAABFU2NFAABRSWRRAABHUmlHAABTSWhTAABJWWdJAABVTWZVAIFRRVVmRQAAUUxmUQAAR1RqRwAAU01qUwAASVxmSQAAVU1nVQAAR1RoRwAAU0tnUwAARVhoRQAAUU1oUQAARFRtRAAAUEttUAAAQltnQgAATk9oTgAAR1JsRwAAU0htUwAARFZxRAAAUEtxUAAAQFB0QAAATEp0TAAARU4AUVqDJ0UAAFEAHEVSZkUAAFFPZVEAAEdTbEcAAFNQbFMAAElZZkkAAFVUZlUAgVNFVWhFAABRSWdRAABHVGpHAABTSGlTAABJWmZJAABVS2ZVAABHVGdHAABTSWdTAABFV2dFAABRSmZRAABEU3BEAABQTHBQAABCWGdCAABOS2dOAABEU2lEAABQRWlQAABFT2tFAABRR2xRAABHUXBHAABTSXBTAABEVmtEAABQSWpQAABAUW5AAABMSG9MAABFU2NFAABRSWNRAABHUmlHAABTSWlTAABJWWZJAABVTWZVAIFSRVVmRQAAUUxmUQAAR1RqRwAAU01pUwAASVxnSQAAVU1nVQAAR1RnRwAAU0toUwAARVhoRQAAUU1oUQAARFRtRAAAUEtsUAAAQltoQgAATk9nTgAAR1JtRwAAU0htUwAARFZwRAAAUEtxUAAAQFB1QAAATEppTAAARU4AUVqDHUUAAFEAAElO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' },
  { id: 'elise', title: 'エリーゼのために', composer: 'ベートーヴェン', theme: 'moon', dur: 165,
    midi: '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' },
  { id: 'lake', title: '星降る湖', composer: 'オリジナル', theme: 'moon', dur: 181,
    midi: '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' },
  { id: 'letter', title: '雨あがりの手紙', composer: 'オリジナル', theme: 'sakura', dur: 120,
    midi: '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' },
  { id: 'comet', title: '彗星', composer: 'オリジナル', theme: 'ember', dur: 105,
    midi: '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' },
  { id: 'dawn', title: '朝焼けの街へ', composer: 'オリジナル', theme: 'prism', dur: 169,
    midi: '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' }
];

/* ---- はじめる ---- */
ui.safeArea();
ui.init();
if (view.init()) {
  ui.demo();
  const loop = now => { if (!window.__still) { if (player.demo && player.time() > player.song.duration + 2) player.seek(-2); view.frame(now); ui.tick(); } requestAnimationFrame(loop); };
  requestAnimationFrame(loop);
} else ui.toast('このブラウザでは映像を表示できません。SafariやChromeを最新版にして開いてください。');
