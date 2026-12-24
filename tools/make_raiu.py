"""オリジナル曲「雷雨」（ニ短調の超絶技巧幻想曲）を作る。Claude 作曲。

人の手では弾けないことを前提にした曲：3〜4層の同時進行、鍵盤の端から端までの走句、
左右が反対に走る半音階、両手のグリッサンドなど。

使い方：
    python3 tools/make_raiu.py            # MIDIの base64 を標準出力へ（script.js の SONGS に貼る）
    python3 tools/make_raiu.py raiu.mid   # MIDIファイルに書き出す
"""
import base64
import random
import struct
import sys

TPB = 480
rng = random.Random(7)

notes = []   # (開始拍, 長さ拍, 音, 強さ, 手 0=右 1=左)
pedals = []  # (拍, 踏んでいるか)
tempos = []  # (拍, BPM)


def note(beat, dur, pitch, vel, hand):
    if 21 <= pitch <= 108:
        t = beat + rng.uniform(-0.004, 0.004) if beat > 0.01 else beat
        v = max(12, min(127, int(vel + rng.uniform(-3, 3))))
        notes.append((max(0.0, t), dur, pitch, v, hand))


def R(beat, dur, pitch, vel):
    note(beat, dur, pitch, vel, 0)


def L(beat, dur, pitch, vel):
    note(beat, dur, pitch, vel, 1)


def pedal(beat, length):
    """beat で踏み替えて、length 拍ぶん踏む"""
    pedals.append((beat + 0.04, True))
    pedals.append((beat + length - 0.02, False))


def tempo(beat, bpm):
    tempos.append((beat, bpm))


def tones(pcs, lo, hi):
    return [p for p in range(lo, hi + 1) if p % 12 in pcs]


def nearest(pcs, pitch):
    """pitch 以上で、和音の構成音にあたる一番低い音"""
    while pitch % 12 not in pcs:
        pitch += 1
    return pitch


# 和音： (構成音, 根音の番号)
Dm = ((2, 5, 9), 2)
Gm = ((7, 10, 2), 7)
A7 = ((9, 1, 4, 7), 9)
Bb = ((10, 2, 5), 10)
Em7 = ((4, 7, 10, 2), 4)
F = ((5, 9, 0), 5)
CE = ((0, 4, 7), 4)
C7 = ((0, 4, 7, 10), 0)
Gm7 = ((7, 10, 2, 5), 7)
FC = ((5, 9, 0), 0)
Dim = ((1, 4, 7, 10), 1)


def low(pc, base=24):
    """base 以上で、その音名の一番低い音（低音用）"""
    p = base
    while p % 12 != pc:
        p += 1
    return p


def big_chord(beat, dur, pitches_r, pitches_l, vel, roll=0.0):
    for i, p in enumerate(pitches_l):
        L(beat + i * roll, dur - i * roll, p, vel)
    for i, p in enumerate(pitches_r):
        R(beat + (len(pitches_l) + i) * roll, dur - (len(pitches_l) + i) * roll, p, vel + 2)


def run(beat, step, pitches, v0, v1, hand, hold=1.6):
    n = len(pitches)
    for i, p in enumerate(pitches):
        note(beat + i * step, step * hold, p, v0 + (v1 - v0) * i / max(1, n - 1), hand)


HARM_D = (2, 4, 5, 7, 9, 10, 1)  # ニ短調（和声的）の音

b = 0.0  # いまの拍

# ================= 1. 序奏：雷鳴（♩=66） =================
tempo(b, 66)
pedal(b, 4)
big_chord(b, 4, [62, 65, 69, 74, 77, 81, 86], [26, 38, 45, 50], 112, 0.025)
for i in range(24):  # 低音のトレモロ
    L(b + 1 + i * 0.125, 0.2, 26 if i % 2 == 0 else 38, 46 + i * 2)
b += 4
pedal(b, 4)
casc = list(reversed(tones((1, 4, 7, 10), 49, 101)))
run(b, 0.125, casc, 96, 62, 0)
run(b + 0.0625, 0.125, [p - 12 for p in casc], 82, 52, 1)
big_chord(b + 2.5, 1.5, [73, 76, 79, 82, 85], [25, 37], 104)
b += 4
pedal(b, 4)
big_chord(b, 4, [67, 70, 74, 79, 82, 86, 91], [26, 38, 43, 50], 114, 0.025)
for i in range(24):
    L(b + 1 + i * 0.125, 0.2, 26 if i % 2 == 0 else 38, 50 + i * 2)
b += 4
pedal(b, 2)
pedal(b + 2, 2)
sweep = [p for p in range(33, 100) if p % 12 in HARM_D]
run(b, 3.0 / len(sweep), sweep, 48, 108, 0)
run(b + 0.02, 3.0 / len(sweep), [p - 12 for p in sweep], 44, 96, 1)
big_chord(b + 3, 1, [81, 85, 88, 93], [21, 33, 45], 116)
b += 4
tempo(b, 60)
pedal(b, 3)
big_chord(b, 3, [61, 64, 67, 69, 73, 76, 81], [21, 33, 45, 49, 52], 110, 0.03)
b += 4

# ================= 2. 第1主題：嵐（♩=138） =================
THEME = [  # 1小節ごとの (和音2つ, 旋律)
    ((Dm, Dm), [(69, 1), (74, 1), (76, .5), (77, .5), (81, 1)]),
    ((Dm, Dm), [(79, 1.5), (77, .5), (76, 1), (74, 1)]),
    ((Gm, Gm), [(70, 1), (74, 1), (77, .5), (79, .5), (82, 1)]),
    ((A7, A7), [(81, 1.5), (79, .5), (77, .5), (76, .5), (73, 1)]),
    ((Bb, Bb), [(74, 1), (77, 1), (81, .5), (82, .5), (86, 1)]),
    ((Gm, Gm), [(84, 1.5), (82, .5), (81, 1), (79, 1)]),
    ((Em7, A7), [(77, 1), (76, .5), (74, .5), (76, 1), (79, 1)]),
    ((A7, A7), [(73, 2), (76, 1), (81, 1)]),
]
END = ((A7, Dm), [(73, 1), (76, .5), (79, .5), (86, 2)])


def lh_wave(beat, chord, beat_no, vel):
    """左手：1拍に6つ、3オクターブを上下する分散和音"""
    pcs, root = chord
    r = low(root, 33)
    seq = [r]
    p = r
    while len(seq) < 7:
        p = nearest(pcs, p + 5)
        seq.append(p)
    part = seq[:6] if beat_no % 2 == 0 else seq[::-1][:6]
    for i, q in enumerate(part):
        L(beat + i / 6, 0.22, q, vel + (8 if i == 0 else 0))
    if beat_no % 2 == 0:
        L(beat, 0.5, low(root, 21), vel + 18)


def theme_a(start, repeat):
    b = start
    bars = THEME[:] if not repeat else THEME[:7] + [END]
    for n, (chords, melody) in enumerate(bars):
        for k in range(4):
            pedal(b + k, 1)
            lh_wave(b + k, chords[k // 2], k, 54 if not repeat else 60)
        t = 0.0
        for p, d in melody:
            pcs = chords[int(t // 2)][0]
            v = 98 if not repeat else 106
            R(b + t, d * 0.95, p, v - 8)
            R(b + t, d * 0.95, p + 12, v + 6)
            inner = tones(pcs, p + 3, p + 10)
            for q in inner[:2 if repeat else 1]:
                R(b + t, d * 0.9, q, v - 24)
            # 旋律の伸びている間は、和音の連打
            k = 0.25
            while k < d - 0.1:
                for q in tones(pcs, p - 9, p - 1)[-2:]:
                    R(b + t + k, 0.2, q, 46 if not repeat else 54)
                k += 0.25
            t += d
        if repeat:  # 2回目は、高音の雨が加わる
            for k in (1, 3):
                pcs = chords[k // 2][0]
                drops = list(reversed(tones(pcs, 74, 89)))[:8]
                run(b + k, 0.125, drops, 62, 40, 0, 1.2)
        b += 4
    return b


tempo(b, 138)
b = theme_a(b, False)
b = theme_a(b, True)

# ================= 3. 経過部：半音階の渦 =================
for bar in range(2):  # 右手は短3度の半音階、左手はオクターブで下る
    pedal(b, 2)
    pedal(b + 2, 2)
    for i in range(24):
        j = i if bar == 0 else 23 - i
        base = 62 + bar * 12 + j
        R(b + i / 6, 0.18, base, 62 + i)
        R(b + i / 6, 0.18, base + 3, 62 + i)
    for i in range(8):
        p = 50 - bar * 8 - i
        L(b + i * 0.5, 0.4, p, 92)
        L(b + i * 0.5, 0.4, p - 12, 96)
    b += 4
tempo(b, 132)
dims = tones((1, 4, 7, 10), 25, 106)
for bar, (lo_i, vel) in enumerate([(0, 66), (6, 84)]):  # 両手が交互に駆け上がる
    pedal(b, 4)
    for i in range(16):
        k = lo_i + i
        chord4 = dims[k:k + 3]
        hand = L if i % 2 == 0 else R
        for p in chord4:
            hand(b + i * 0.25, 0.22, p + (0 if i % 2 == 0 else 12), vel + i)
    b += 4
tempo(b - 2, 112)

# ================= 4. 第2主題：雨あがりの光（ヘ長調・♩=80） =================
SONG = [
    ((F, F), [(72, 2), (69, 1), (72, 1)]),
    ((CE, CE), [(79, 3), (76, 1)]),
    ((Dm, Dm), [(77, 1.5), (76, .5), (74, 1), (69, 1)]),
    ((Bb, Bb), [(74, 3), (72, .5), (74, .5)]),
    ((F, F), [(72, 1), (77, 1), (81, 1.5), (79, .5)]),
    ((Gm7, Gm7), [(79, 1), (77, .5), (76, .5), (74, 2)]),
    ((FC, C7), [(77, 1), (76, .5), (74, .5), (72, 1), (76, 1)]),
    ((F, F), [(77, 4)]),
]


def wave(beat, pcs, lo, hi, count, step, vel, up_first=True):
    """lo〜hi を往復する分散和音"""
    ts = tones(pcs, lo, hi)
    cycle = ts + ts[-2:0:-1]
    if not up_first:
        cycle = cycle[len(ts) - 1:] + cycle[:len(ts) - 1]
    for i in range(count):
        p = cycle[i % len(cycle)]
        note(beat + i * step, step * 2, p, vel + (p - lo) * 0.22, 1 if p < 60 else 0)


for n, (chords, melody) in enumerate(SONG):
    tempo(b, 80 if n < 7 else 68)
    pedal(b, 2)
    pedal(b + 2, 2)
    for half in range(2):
        pcs, root = chords[half]
        L(b + half * 2, 1.9, low(root, 29), 68)
        L(b + half * 2, 1.9, low(root, 29) + 12, 60)
        wave(b + half * 2 + 0.125, pcs, 48 if n < 4 else 52, 91 if n < 4 else 100, 15, 0.125, 30)
    t = 0.0
    for p, d in melody:
        R(b + t, d * 1.0, p, 94 + n)
        if d >= 1:
            R(b + t, d * 1.0, p - 12, 76 + n)
        t += d
    b += 4

# ================= 5. 展開部：稲妻（♩=144） =================
tempo(b, 144)
MOTIF = [(69, 1), (74, 1), (76, .5), (77, .5), (81, 1)]
for seq, shift in enumerate((0, 3, 6, 9)):  # 短3度ずつせり上がる
    pcs = tuple((x + shift) % 12 for x in (2, 5, 9))
    scale = [(x + shift) % 12 for x in HARM_D]
    root = (2 + shift) % 12
    for k in range(4):
        pedal(b + k, 1)
    t = 0.0
    for p, d in MOTIF:
        q = p + shift
        for x in [q, q + 12] + tones(pcs, q + 3, q + 9)[:2]:
            R(b + t, d * 0.8, x, 100 + seq * 3)
        t += d
    ladder = [p for p in range(low(root, 26), 76) if p % 12 in scale]
    for i in range(16):  # 左手はオクターブの音階
        p = ladder[i]
        L(b + i * 0.25, 0.2, p, 78 + i)
        L(b + i * 0.25, 0.2, p + 12, 70 + i)
    b += 4
    dim = tuple((x + shift) % 12 for x in (1, 4, 7, 10))
    for k in range(4):
        pedal(b + k, 1)
    fall = list(reversed(tones(dim, 41, 89)))
    for i in range(32):
        p = fall[i % len(fall)]
        R(b + i * 0.125, 0.2, p, 88 - (i % len(fall)))
        if i % 2 == 0:
            R(b + i * 0.125, 0.2, p - 12, 64)
    for k in range(4):
        r = low(root, 26)
        for p in [r, r + 12] + tones(pcs, r + 14, r + 24)[:3]:
            L(b + k, 0.45, p, 92 + seq * 4)
    b += 4
tempo(b, 120)
pedal(b, 4)
big_chord(b, 1, [73, 76, 79, 81, 85, 88], [21, 33, 45, 49], 116)
climb = tones((9, 1, 4, 7), 33, 105)
run(b + 1, 3.0 / len(climb), climb, 70, 112, 0)
run(b + 1.05, 3.0 / len(climb), [p - 12 for p in climb], 60, 100, 1)
b += 4

# ================= 6. 頂点：虹（ニ長調・♩=76） =================
for n, (chords, melody) in enumerate(SONG):
    tempo(b, 76 if n < 7 else 60)
    for k in range(4):
        pedal(b + k, 1)
    ch = [(tuple((x - 3) % 12 for x in c[0]), (c[1] - 3) % 12) for c in chords]
    for half in range(2):
        pcs, root = ch[half]
        r = low(root, 26)
        L(b + half * 2, 1.0, r, 100)
        L(b + half * 2, 1.0, r - 12, 96)
        wave(b + half * 2 + 0.125, pcs, 38, 66, 15, 0.125, 42)  # 下の波
        sparkle = list(reversed(tones(pcs, 72, 89)))  # 上の雨
        for i in range(16):
            R(b + half * 2 + i * 0.125, 0.16, sparkle[i % len(sparkle)], 40 + (8 if i % 4 == 0 else 0))
        for beat in (half * 2 + 1, half * 2 + 1.5):  # 中の和音
            for p in tones(pcs, 55, 66)[:3]:
                R(b + beat, 0.45, p, 56)
    t = 0.0
    for p, d in melody:
        q = p - 3
        pcs = ch[int(t // 2)][0]
        for x, v in [(q, 104), (q + 12, 112)] + [(x, 80) for x in tones(pcs, q + 3, q + 9)[:2]]:
            R(b + t, d * 0.98, x, v)
        t += d
    b += 4

# ================= 7. 終結部：大嵐（♩=168） =================
tempo(b, 160)
D = ((2, 6, 9), 2)
G = ((7, 11, 2), 7)
A = ((9, 1, 4), 9)
for n, (pcs, root) in enumerate([D, G, Em7, A7]):  # 両手の和音が交互に打ち鳴らされる
    for k in range(4):
        pedal(b + k, 1)
    up = tones(pcs, 57, 93)
    dn = tones(pcs, 33, 62)
    for i in range(16):
        k = i // 2
        if i % 2 == 0:
            for p in dn[k % (len(dn) - 3):][:3]:
                L(b + i * 0.25, 0.2, p, 86 + n * 4 + (10 if i % 4 == 0 else 0))
        else:
            for p in up[k % (len(up) - 3):][:4]:
                R(b + i * 0.25, 0.2, p, 88 + n * 4)
    for k in (0, 2):
        L(b + k, 0.6, low(root, 21), 110)
    b += 4
tempo(b, 168)
for bar in range(2):  # 反進行の半音階（ペダルなし）
    for i in range(32):
        up_p = (50 + i) if bar == 0 else (96 - i)
        dn_p = (48 - (i if i < 27 else 54 - i)) if bar == 0 else (26 + i)
        R(b + i * 0.125, 0.12, up_p, 70 + i)
        R(b + i * 0.125, 0.12, up_p + 12, 60 + i)
        L(b + i * 0.125, 0.12, dn_p, 70 + i)
        if i % 2 == 0:
            L(b + i * 0.125, 0.2, dn_p + 7, 62 + i)
    b += 4
white = [p for p in range(21, 90) if p % 12 in (0, 2, 4, 5, 7, 9, 11)]
scale_d = [p for p in range(21, 90) if p % 12 in (2, 4, 6, 7, 9, 11, 1)]
# 両手のグリッサンド（弦が長く残らないように、ペダルは踏まない）
run(b, 2.0 / len(scale_d), scale_d, 46, 98, 0, 1.0)  # 右手は上り
run(b + 0.03, 2.0 / len(scale_d), list(reversed(scale_d)), 46, 94, 1, 1.0)  # 左手は下り
run(b + 2, 2.0 / len(white), list(reversed(white)), 96, 56, 0, 1.0)  # そのまま一気に下り
run(b + 2 + 1.0, 1.0 / 30, white[-30:], 60, 104, 1, 1.0)  # 最後に駆け上がる
b += 4
tempo(b, 144)
for n, (pcs, root) in enumerate([Bb, Bb, C7, C7, D, D, D, D]):  # 連打（変ロ→ハ→ニ）
    pedal(b, 1)
    r = low(root, 21)
    right = tones(pcs, 62 + n, 89)[:5]
    big_chord(b, 0.4, right, [r, r + 12, r + 19], 104 + n * 2)
    for p in tones(pcs, r + 24, r + 36)[:3]:
        L(b + 0.5, 0.3, p, 88 + n * 2)
    for p in [q + 12 for q in right[:2]]:
        R(b + 0.5, 0.3, p, 84 + n * 2)
    b += 1
tempo(b, 84)
pedal(b, 4)
final = tones((2, 6, 9), 50, 98)
run(b, 0.0625, final, 80, 112, 0, 1.0)
for i, p in enumerate(final):
    R(b + i * 0.0625, 4 - i * 0.0625, p, 100)
for i, p in enumerate((26, 38, 45, 50)):
    L(b + i * 0.02, 4, p, 112)
b += 4
tempo(b, 60)
pedal(b, 4)
big_chord(b, 4, [74, 78, 81, 86, 90, 93, 98], [26, 38, 45, 50, 54], 120, 0.008)
L(b, 4, 21 + 5, 120)


# ================= MIDIに書き出す =================
def vlq(n):
    out = [n & 127]
    n >>= 7
    while n:
        out.append(128 | (n & 127))
        n >>= 7
    return bytes(reversed(out))


def track(events):
    events.sort(key=lambda e: (e[0], e[1]))
    out, last = bytearray(), 0
    for tick, _, data in events:
        out += vlq(tick - last) + data
        last = tick
    out += b'\x00\xff\x2f\x00'
    return b'MTrk' + struct.pack('>I', len(out)) + bytes(out)


def build():
    tracks = [track([(int(bt * TPB), 0, b'\xff\x51\x03' + struct.pack('>I', int(60e6 / bpm))[1:]) for bt, bpm in tempos])]
    for hand in (0, 1):
        ev = []
        for beat, dur, pitch, vel, h in notes:
            if h != hand:
                continue
            on = int(beat * TPB)
            off = max(on + 20, int((beat + dur) * TPB))
            ev.append((on, 2, bytes([0x90 | hand, pitch, vel])))
            ev.append((off, 1, bytes([0x80 | hand, pitch, 0])))
        for beat, down in pedals:
            ev.append((int(beat * TPB), 0, bytes([0xb0 | hand, 64, 127 if down else 0])))
        tracks.append(track(ev))
    return b'MThd' + struct.pack('>IHHH', 6, 1, len(tracks), TPB) + b''.join(tracks)


if __name__ == '__main__':
    data = build()
    if len(sys.argv) > 1:
        open(sys.argv[1], 'wb').write(data)
    else:
        print(base64.b64encode(data).decode())
    print(f'音の数 {len(notes)}、{len(data)} バイト', file=sys.stderr)
