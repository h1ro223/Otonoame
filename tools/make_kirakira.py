import sys, base64, random, math, collections
import music21 as m, mido
sys.path.append(sys.argv[1]); from compose_songs import smf
random.seed(265)
score = m.converter.parse(sys.argv[2] + '/K265.krn')
def read(part, hand):
    bars = {}
    for ms in part.getElementsByClass('Measure'):
        L = []
        for n in ms.recurse().notes:
            off = float(n.getOffsetInHierarchy(ms))
            st = any(a.name in ('staccato', 'staccatissimo') for a in n.articulations)
            for p in (n.notes if n.isChord else [n]):
                L.append(dict(off=off, dur=float(n.duration.quarterLength), p=p.pitch.midi, tie=p.tie.type if p.tie else (n.tie.type if n.tie else None), st=st, grace=n.duration.isGrace, hand=hand, type=n.duration.type))
        bars[ms.number] = L
    return bars
P = [read(score.parts[1 - h], h) for h in (0, 1)]  # 0=左手 1=右手（music21 は右手が先）
print('装飾音', [(h, b, x['off'], x['p']) for h in (0, 1) for b, L in P[h].items() for x in L if x['grace']])
# 正しさの確認：付属のMIDI（くり返しなし）と、鍵ごとの打鍵数を比べる
mine = collections.Counter(x['p'] for H in P for L in H.values() for x in L if x['tie'] in (None, 'start'))
ref = collections.Counter(e.note for t in mido.MidiFile(sys.argv[2] + '/K265.mid').tracks for e in t if e.type == 'note_on' and e.velocity)
print('打鍵数 krn', sum(mine.values()), 'mid', sum(ref.values()), '差', dict((mine - ref) + (ref - mine)))
# 曲の構成：主題と第1〜11変奏は 前半8小節×2・後半16小節×2。第12変奏は最後にコーダ12小節
TEMPO = [96, 100, 100, 102, 102, 96, 104, 112, 88, 104, 108, 56, 132]
DYN = [(66, 52), (72, 55), (70, 66), (72, 56), (72, 62), (62, 50), (80, 68), (82, 64), (58, 46), (72, 62), (80, 64), (64, 46), (86, 68)]
ev, beats, T = [], [], 0.0
for v in range(13):
    s = 24 * v + 1
    A, B = list(range(s, s + 8)), list(range(s + 8, s + 24))
    plan = [(A, 0), (A, 1), (B, 0), (B, 1)] + ([(list(range(s + 24, s + 36)), 2)] if v == 12 else [])
    qsec = 60 / TEMPO[v]; blen = 3.0 if v == 12 else 2.0
    if v: T += 0.8 if v in (8, 11, 12) else 0.5
    tied = {}
    for bars, rep in plan:
        for i, b in enumerate(bars):
            last = v == 12 and b == 324
            slow = 1.0
            if rep == 1 and bars is B and i >= len(bars) - 2: slow = 1.06 + 0.06 * (i - (len(bars) - 2))  # 段落の終わりは少しゆるめる
            if v == 12 and rep == 2 and i >= len(bars) - 2: slow = 1.08 + 0.1 * (i - (len(bars) - 2))
            q = qsec * slow
            arch = 7 * math.sin(math.pi * (i % 8 + 0.5) / 8) - 3
            items = [x for h in (0, 1) for x in P[h].get(b, [])]
            tops = {}
            for x in items:
                if x['hand'] == 1 and not x['grace']: tops[x['off']] = max(tops.get(x['off'], 0), x['p'])
            graces = [x for x in items if x['grace']]
            for x in items:
                h = x['hand']
                t = T + x['off'] * q
                if x['grace']:
                    same = [g for g in graces if g['off'] == x['off'] and g['hand'] == h]
                    k = same.index(x); t -= 0.07 * (len(same) - k); d = 0.08
                else:
                    d = x['dur'] * q
                if x['tie'] in ('stop', 'continue') and (h, x['p']) in tied:
                    tied[(h, x['p'])][1] = t + d - 0.01
                    continue
                end = t + (d * 0.45 if x['st'] else d - 0.012)
                vel = DYN[v][0 if h == 1 else 1] + arch
                vel += 5 if x['off'] == 0 else (2 if x['off'] == int(x['off']) else -2)
                if h == 1: vel += 5 if x['p'] == tops.get(x['off']) else -6
                if rep == 1: vel -= 5
                if v == 12 and rep == 2: vel += i * 0.7
                if x['grace']: vel -= 10
                e = [t + random.uniform(-0.006, 0.006), end, x['p'], int(max(24, min(112, vel + random.uniform(-2.5, 2.5)))), h]
                ev.append(e)
                if x['tie'] == 'start': tied[(h, x['p'])] = e
            for k in range(int(blen)):  # 細かい音がない拍だけ、浅くペダルを踏む
                inbeat = [x for x in items if x['off'] < k + 1 and x['off'] + x['dur'] > k]
                if inbeat and all(x['dur'] >= 0.5 and not x['st'] and not x['grace'] for x in inbeat) or last: beats.append((T + k * q + 0.03, T + (k + 1) * q - 0.04))
            T += blen * q
ev.sort()
for e in ev:
    if e[1] <= e[0]: e[1] = e[0] + 0.05
ped = [x for a, b in beats for x in ((a, True), (b, False))]
data = smf(ev, ped)
open(sys.argv[3], 'w').write(base64.b64encode(data).decode())
print('notes', len(ev), 'sec', round(T), 'b64', len(data) * 4 // 3, 'pedal', len(beats))
# ---- きらきら星（やさしい編曲） ----
ev, ped, T, q = [], [], 0.0, 60 / 92
C = {'C': (48, 55, 52, 55), 'F': (53, 60, 57, 60), 'Dm': (50, 57, 53, 57), 'G7': (43, 50, 47, 53), 'G': (43, 50, 47, 50)}
def note(t, d, p, v, h): ev.append([t + random.uniform(-0.005, 0.005), t + d - 0.012, p, int(v + random.uniform(-2, 2)), h])
def half(t, name, v, octave=0):
    for k, p in enumerate(C[name]): note(t + k * q / 2, q / 2, p, v + (4 if k == 0 else 0), 0)
    ped.extend([(t + 0.03, True), (t + 2 * q - 0.04, False)])
A = [('C C', '72:1 72:1 79:1 79:1'), ('F C', '81:1 81:1 79:2'), ('Dm C', '77:1 77:1 76:1 76:1'), ('G7 C', '74:1 74:1 72:2')]
B = [('C F', '79:1 79:1 77:1 77:1'), ('C G', '76:1 76:1 74:2'), ('C F', '79:1 79:1 77:1 77:1'), ('C G', '76:1 76:1 74:2')]
for name in ('C', 'F', 'C', 'G7'): half(T, name, 44); T += 2 * q
for verse in (0, 1):
    for i, (ch, mel) in enumerate(A + B + A):
        a, b = ch.split()
        half(T, a, 46 + verse * 4); half(T + 2 * q, b, 46 + verse * 4)
        t = T
        for j, tok in enumerate(mel.split()):
            p, d = tok.split(':'); d = float(d) * q
            v = 68 + verse * 4 + 6 * math.sin(math.pi * (i % 4 + j / 4) / 4) + (4 if j == 0 else 0)
            note(t, d, int(p) + 12 * verse, v - 4 * verse, 1)
            if verse: note(t, d, int(p), v - 16, 1)
            t += d
        T += 4 * q
    T += q
for k, p in enumerate((36, 48, 55, 64, 72, 76, 79, 84)): note(T + k * 0.09, 5 - k * 0.09, p, 54 + k, 0 if p < 60 else 1)
ped.extend([(T + 0.02, True), (T + 5, False)]); T += 5
data = smf(sorted(ev), ped)
open(sys.argv[4], 'w').write(base64.b64encode(data).decode())
print('きらきら星 notes', len(ev), 'sec', round(T), 'b64', len(data) * 4 // 3)
