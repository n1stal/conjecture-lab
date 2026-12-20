#!/usr/bin/env python3
"""First Light | original 36 s score for Conjecture Lab.

Run with Python, NumPy, SciPy, pyloudnorm and g++ on Linux. All sources are
synthesised locally, including the room responses. No input audio or MIDI.
"""

import os
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
TMP = ROOT / ".tmp"
TMP.mkdir(exist_ok=True)
os.environ.update(TMPDIR=str(TMP), OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
tempfile.tempdir = str(TMP)
import argparse
import ctypes as C
import struct
import subprocess
import time

import numpy as np
import pyloudnorm
from scipy import signal
from scipy.interpolate import PchipInterpolator

SR = 48000
LENGTH = 36
N = SR * LENGTH
TAU = 2 * np.pi
START = time.monotonic()


def log(message):
    print(f"{time.monotonic() - START:5.1f}s  {message}", flush=True)


def ns(s):
    return round(s * SR)


def tvec(n):
    return np.arange(n, dtype=float) / SR


def db(d):
    return 10 ** (d / 20)


def rms(y):
    return np.sqrt(np.mean(np.square(y), dtype=float))


def to_db(x):
    return 20 * np.log10(np.maximum(x, 1e-10))


def smooth(x):
    v = np.clip(x, 0.0, 1.0)
    return (3.0 - 2.0 * v) * v * v


def key(name):
    return (
        {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}[name[0]]
        + (12 * (int(name[-1]) + 1))
        + name.count("#")
        - name.count("b")
    )


def freq(name):
    return 440.0 * 2 ** ((key(name) - 69) / 12.0)


def width(y, amount):
    mid = y.mean(axis=1)
    side = (y[:, 0] - y[:, 1]) * (amount * 0.5)
    return np.column_stack((mid + side, mid - side))


def place(dst, when, x, pan=0.0):
    # Equal power at centre, without a change of level when the image is moved.
    start = ns(when)
    lo = max(0, -start)
    hi = min(len(x), len(dst) - start)
    if lo >= hi:
        return
    g = np.sqrt([1.0 - pan, 1.0 + pan])
    v = x[lo:hi]
    if v.ndim == 1:
        v = v[:, None]
    dst[start + lo : start + hi] += v * g


def filt(x, cut, mode="lowpass", order=2):
    return signal.sosfilt(signal.butter(order, cut, btype=mode, fs=SR, output="sos"), x, axis=0)


def band(x, low, high, order=2):
    return filt(x, [low, high], "bandpass", order)


def noise(rng, n, low, high, order=2):
    v = band(rng.standard_normal(n), low, high, order)
    return v / (rms(v) + 1e-9)


def curve(vals, t):
    # Cubic interpolation with no overshoots (for the bow and volume faders).
    a, b = zip(*vals)
    return PchipInterpolator(a, b)(np.clip(t, a[0], a[-1]))


def eq(x, *filters):
    for f, q, d in filters:
        # Peaking sections have reciprocal boost / cut responses.
        w = TAU * f / SR
        A = 10 ** (d / 40)
        al = np.sin(w) / (2 * q)
        b = np.array([1 + al * A, -2 * np.cos(w), 1 - al * A])
        a = np.array([1 + al / A, -2 * np.cos(w), 1 - al / A])
        x = signal.lfilter(b, a, x, axis=0)
    return x


def damp(x, d):
    return x / (1.0 + d * x * x) ** 0.5


def stereo():
    return np.zeros((N, 2), np.float32)


def load_models():
    source = ROOT / "instruments.cpp"
    target = TMP / "instruments.so"
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-fPIC", "-shared", str(source), "-o", str(target)], check=True
    )
    lib = C.CDLL(str(target))
    pf = np.ctypeslib.ndpointer(np.float32, flags="C_CONTIGUOUS")
    lib.felt.argtypes = [pf, C.c_int, C.c_int, C.c_double, C.c_uint]
    lib.bowed.argtypes = [pf, C.c_int, C.c_int] + [C.c_double] * 5 + [C.c_uint, C.c_uint, pf]
    lib.felt.restype = lib.bowed.restype = None
    return lib


class Session:
    def __init__(self):
        self.lib = load_models()
        self.rng = np.random.default_rng(108932)
        self.piano = stereo()
        self.figures = stereo()
        self.action = stereo()
        self.bows = [stereo() for _ in range(4)]
        self.brush = stereo()
        self.pn = 0
        self.sn = 0

    def note(self, at, name, vel, end, part="theme", release=0.25):
        # Velocities give the dynamics within the range [0,1].
        r = self.rng
        is_fig = part == "figure"
        is_bass = part == "left"
        onset = at + r.normal(0, 0.0063 if is_fig else 0.0041)
        duration = end - onset
        v = vel * r.uniform(0.966, 1.034)
        m = key(name)
        n = min(N - ns(onset), ns(duration + release))
        y = np.zeros((n, 2), np.float32)
        self.lib.felt(y, n, m, v, 5109 + self.pn)
        self.pn += 1
        pan = np.clip((m - 58) * 0.0125, -0.35, 0.35) + r.uniform(-0.027, 0.027)
        # Bring out the softest pins without levelling all the character
        # of the unisons. Keep the phrasing in the written dynamics.
        cabinet_level = rms(y[: ns(0.124)])
        voicing = (0.733 / max(0.18, cabinet_level)) ** 0.61
        g = (0.83 * v**1.19) * 2 ** (-0.006 * (m - 60)) * voicing
        if is_bass:
            g *= 0.94
        damper = np.float32(1.0 - smooth((tvec(n) - duration) / release))
        y *= damper[:, None] * g
        place(self.figures if is_fig else self.piano, onset, y, pan)
        # The action combines the key, wool on string, and the light
        # return noise of the damper. Low resonances make the attack tactile.
        t = tvec(ns(0.244))
        mechanism = noise(r, len(t), 84, 332) * 0.54 + noise(r, len(t), 380, 1560) * 0.20
        attack = noise(r, len(t), 580, 3220) * 0.54 + noise(r, len(t), 3100, 7100) * 0.143
        keybed = mechanism * np.exp(-t * 36) * (1 - np.exp(-t * 430))
        impact = attack * np.exp(-t * 104) * (1 - np.exp(-t * 1500))
        wood = (
            (
                np.sin(TAU * r.uniform(133, 176) * t)
                + 0.64 * np.sin(TAU * 273 * t)
                + 0.32 * np.sin(TAU * 363 * t)
            )
            * np.exp(-t * 43)
            * (1 - np.exp(-t * 890))
        )
        hit = (0.127 * keybed + 0.097 * impact + 0.101 * wood) * (0.50 + 0.50 * v)
        # The hammer contacts the strings just before they come up to pitch.
        # A diffuse return from the bridge rides under the start of the note.
        wool = noise(np.random.default_rng(311 + self.pn), len(t), 930, 4650)
        wool *= smooth(t / 0.007) * np.exp(-t * 45.0)
        hit += wool * (0.033 + 0.021 * v)
        place(self.action, onset - 0.003, hit * (g**0.84), pan * 0.85)
        # A whisper of key travel and the slightly late second contact with
        # the felt rail, whose timing is independent of the pitch.
        touch = smooth(t / 0.011) * np.exp(-np.maximum(t - 0.013, 0.0) * 52.0)
        touch *= noise(np.random.default_rng(95231 + self.pn), len(t), 123, 850)
        place(self.action, onset - 0.016, touch * 0.023 * g**0.67, pan * 0.70)
        place(self.action, onset + 0.019, wood * 0.048 * g**0.97, pan * 0.62)
        if not is_fig:
            release_noise = noise(r, len(t), 170, 990) * smooth(t / 0.015) * np.exp(-t * 31)
            place(self.action, end + r.uniform(-0.07, 0.06), release_noise * 0.013 * g, pan)

    def pedal(self, at, level):
        r = self.rng
        t = tvec(ns(0.45))
        pump = noise(r, len(t), 51, 183) * 0.85 + noise(r, len(t), 300, 1000) * 0.20
        friction = noise(r, len(t), 770, 2270) * 0.11
        y = (pump + friction) * smooth(t / 0.056) * np.exp(-9 * t) * (1 - smooth((t - 0.35) / 0.09))
        place(self.action, at - 0.075, y * level, -0.066)

    def bow(
        self,
        section,
        at,
        end,
        name,
        vol,
        attack=0.30,
        release=0.28,
        shape=(0.76, 1.0, 0.90),
        scoop=-9.0,
        vib=1.0,
        desk=0,
    ):
        # Each line is a desk of individually played strings.
        r = self.rng
        pos = (
            (0.09, 0.28),
            (0.12, 0.28, 0.46, 0.59),
            (-0.06, -0.32, 0.08, 0.23),
            (-0.53, -0.42, -0.22, -0.62, -0.09, 0.12),
        )[section]
        drift = (-3.0, 3.8, 1.7, -5.7, 4.4, -1.2)
        for chair, p in enumerate(pos):
            identity = 77009 + section * 47 + chair * 599 + desk * 919
            jitter = r.normal(0, 0.017)
            start = at + jitter
            life = end - at + r.normal(0, 0.024)
            rise = attack * r.uniform(0.79, 1.22)
            fall = release * r.uniform(0.83, 1.19)
            n = ns(life + fall)
            t = tvec(n)
            dynamics = curve(list(zip(np.linspace(0, life, len(shape)), shape)), t)
            dynamics *= smooth(t / rise) * smooth((life + fall - t) / fall)
            # Quiet changes of bow, never synchronized across the entire section.
            if life > 2.3:
                for when in np.arange(r.uniform(1.13, 2.4), life - 0.15, r.uniform(1.60, 2.57)):
                    dynamics *= 1 - r.uniform(0.062, 0.204) * np.exp(
                        -(((t - when) / r.uniform(0.046, 0.125)) ** 2)
                    )
            energy = np.ascontiguousarray(dynamics, dtype=np.float32)
            x = np.zeros(n, np.float32)
            f = freq(name)
            intensity = np.clip(0.24 + 1.6 * vol, 0.25, 1.1)
            offset = drift[chair] + r.normal(0, 2.05)
            self.lib.bowed(
                x,
                n,
                section,
                f,
                intensity,
                offset,
                scoop + r.normal(0, 5.0),
                vib,
                81259 + self.sn,
                identity,
                energy,
            )
            # Mix the rosin scrape with sound trapped on the string.
            hair = noise(r, n, 764 + 220 * section, 3930 + 476 * section)
            period = round(SR / f)
            trapped = hair.copy()
            for k in range(1, 9):
                delay = k * period
                trapped[delay:] += (0.73**k) * hair[:-delay]
            hair = 0.61 * hair + 0.39 * trapped
            edge = 1.0 + 1.06 * np.exp(-(((t - 0.68 * rise) / (0.046 + 0.38 * rise)) ** 2))
            x += hair * energy * edge * (0.014 + 0.005 * section)
            level = vol / len(pos) ** 0.5 * r.uniform(0.86, 1.11)
            place(self.bows[section], start, x * level, p + r.uniform(-0.042, 0.042))
            self.sn += 1

    def stroke(self, at, v, kind="tap", pan=0.0):
        # Wool mallet on a muted membrane, palm on wood, and a light sweep of
        # wire. All the resonances and surface noise are generated here.
        r = self.rng
        n = ns(0.82)
        t = tvec(n)
        if kind == "soft":
            f = r.uniform(66.0, 72.0)
            w = t + 0.012 * (1.0 - np.exp(-t * 44))
            y = (
                np.sin(TAU * f * w) * np.exp(-t * 11.3)
                + 0.42 * np.sin(TAU * f * 1.583 * w) * np.exp(-t * 15.3)
                + 0.29 * np.sin(TAU * f * 2.091 * w) * np.exp(-t * 22.2)
            )
            y += noise(r, n, 95, 540) * 0.45 * np.exp(-t * 23.0)
            y += noise(r, n, 630, 1900) * 0.20 * np.exp(-t * 76.0)
            y *= smooth(t / 0.007) * 1.32
        elif kind == "sweep":
            grain = 1 + 0.22 * noise(r, n, 9, 38)
            y = (0.53 * noise(r, n, 430, 1970) + 0.32 * noise(r, n, 1900, 5100)) * grain
            y *= smooth(t / 0.161) * np.exp(-np.maximum(t - 0.144, 0) * 12.0)
            y += (
                0.16
                * noise(r, n, 170, 400)
                * smooth(t / 0.13)
                * np.exp(-np.maximum(t - 0.14, 0) * 10.0)
            )
            at -= 0.149
            y *= 0.705
        else:
            y = (0.59 * noise(r, n, 170, 600) + 0.41 * noise(r, n, 880, 3900)) * np.exp(-t * 36)
            y += 0.42 * np.sin(TAU * r.uniform(330, 370) * t) * np.exp(-t * 46)
            y *= smooth(t / 0.0028) * 1.255
        y *= smooth((0.82 - t) / 0.070)
        place(self.brush, at + r.normal(0, 0.007), y * v, pan)


def record():
    import performance

    session = Session()
    performance.piano(session)
    log(f"{session.pn} piano attacks")
    performance.strings(session)
    log(f"{session.sn} individual bow strokes")
    performance.percussion(session)
    log("skin and brush")
    stems = {
        "piano": session.piano,
        "figures": session.figures,
        "action": session.action,
        "bass": session.bows[0],
        "cello": session.bows[1],
        "viola": session.bows[2],
        "violins": session.bows[3],
        "brush": session.brush,
    }
    return stems


def inspect(stems):
    for name, v in stems.items():
        print(
            f"{name:>12s}  pk {to_db(abs(v).max()):6.1f}  rms {to_db(rms(v)):6.1f} | ",
            " ".join(f"{to_db(rms(seg)):5.1f}" for seg in np.split(v, 9)),
            flush=True,
        )


# Acoustics --------------------------------------------------------------------
def room_impulse(seed, rt, predelay):
    """Two-microphone response. Shared directional taps on the nearest walls give
    way to a diffuse field with separate octave-dependent decay constants."""
    r = np.random.default_rng(seed)
    n = ns(rt * 1.17 + 0.085)
    t = tvec(n)
    early = np.zeros((n, 2))
    tap_pos = predelay + np.array(
        [0.0, 0.0036, 0.0077, 0.0132, 0.0169, 0.0224, 0.0287, 0.0351, 0.0459, 0.0607, 0.0734]
    )
    for j, d0 in enumerate(tap_pos):
        direction = r.uniform(-0.88, 0.88)
        tau = r.uniform(0.00049, 0.00086)
        scale = (1 if j in (0, 1, 3, 7, 10) else -1) * np.exp(-0.145 * j)
        for side in (-1, 1):
            arrival = ns(d0 + side * tau * direction)
            early[arrival, (side + 1) // 2] = scale * np.sqrt(1 + side * 0.66 * direction)
    early = filt(early, 5650)
    # Adjust for the high frequency damping of the taps.
    early /= np.sqrt(np.mean(np.sum(early**2, axis=0)) / 0.233)
    x = r.standard_normal((n, 3))
    late = np.zeros((n, 2))
    for lo, hi, rate, g, shared in [
        (85, 345, 0.975, 0.87, 0.49),
        (345, 1900, 1.0, 1.0, 0.28),
        (1900, 4800, 0.787, 0.81, 0.157),
        (4800, 10000, 0.541, 0.49, 0.136),
    ]:
        env = np.exp(-6.908 * np.maximum(t - predelay - 0.017, 0) / (rt * rate))
        env *= smooth((t - predelay - 0.006) / 0.046) * smooth((rt * 1.17 - t) / 0.125)
        z = band(x, lo, hi)
        diffuse = (1.0 - shared**2) ** 0.5 * z[:, :2] + shared * z[:, 2, None]
        late += diffuse * g * env[:, None] / np.linalg.norm(env)
    return early * 0.51 + late


def convolve(x, h):
    return signal.fftconvolve(x, h, mode="full", axes=0)[:N]


def space(x, h, send_db, spread=0.58):
    direct = width(x, spread)
    wet = convolve(direct, h)
    wet = band(wet, 119, 7360, 2)
    return wet * (rms(x) / (1.0e-10 + rms(wet))) * db(send_db)


def cabinet(x):
    # A short stereo reflection off the open lid, followed by the resonant
    # board. Its early field places the close details within the room.
    r = np.random.default_rng(34971)
    t = tvec(ns(0.189))
    h = np.zeros((len(t), 2))
    for ch in range(2):
        for hz, tau, g in [
            (95, 0.043, 0.48),
            (128, 0.034, 0.65),
            (159, 0.041, 0.72),
            (217, 0.054, 0.78),
            (272, 0.031, 0.74),
            (325, 0.037, 0.7),
            (396, 0.037, 0.72),
            (475, 0.023, 0.82),
            (586, 0.031, 0.72),
            (684, 0.021, 0.64),
            (781, 0.028, 0.79),
            (901, 0.021, 0.63),
            (1013, 0.017, 0.74),
            (1208, 0.012, 0.78),
            (1370, 0.017, 0.59),
            (1597, 0.011, 0.59),
            (1990, 0.012, 0.51),
            (2510, 0.008, 0.37),
            (3236, 0.006, 0.31),
        ]:
            p = t - r.uniform(0.0007, 0.0025)
            h[:, ch] += (
                g
                * np.sin(TAU * hz * r.uniform(0.952, 1.049) * p + r.uniform(-1, 1))
                * np.exp(-p / tau)
                * smooth(p / 0.001)
            )
    h *= smooth((t[-1] - t)[:, None] / 0.019)
    room = convolve(width(x, 0.76), h)
    return room * (rms(x) / rms(room))


def sympathetic(y):
    # Open dampers. Only the frequencies present in the performance excite
    # these strings. Each mic sees a different, very quiet aftersound.
    t = tvec(ns(1.51))
    h = np.zeros((len(t), 2))
    r = np.random.default_rng(231722)
    for k in range(42, 99):
        f = 440 * 2 ** ((k - 69) / 12.0)
        for ch in range(2):
            hz = f * 2 ** ((r.normal(0, 1.3) + 0.53 * ((k - 64) / 19.0) ** 3) / 1200.0)
            tau = r.uniform(0.132, 0.313) * (370 / f) ** 0.14
            g = r.uniform(0.66, 1.27) * (hz / 350.0) ** 0.23
            h[:, ch] += g * np.sin(TAU * hz * t + r.uniform(-np.pi, np.pi)) * np.exp(-t / tau)
    h *= smooth(t[:, None] / 0.053) * smooth((t[-1] - t[:, None]) / 0.091)
    result = convolve(width(y, 0.59), h)
    return result * (rms(y) / rms(result))


def bus_mix(stems):
    t = tvec(N)
    p = stems["piano"]
    fig = stems["figures"]
    hammer = stems["action"]
    p = eq(p, (179, 0.76, -2.0), (426, 1.0, -0.8), (1210, 0.73, -1.46), (2440, 0.74, -1.61))
    fig = eq(fig, (270, 0.78, -1.7), (1200, 0.75, -2.5))
    p = band(p, 46, 6900, 2) + db(-3.85) * band(fig, 112, 5500, 2)
    p += db(-13.95) * cabinet(p) + db(-16.75) * sympathetic(p)
    p += db(5.15) * band(hammer, 68, 7600)
    p = width(p, 1.34)
    # The same instrument across two distances. Move in close at dawn and at
    # the title, then give the ensemble more of the middle of the stereo image.
    p *= db(
        curve(
            [
                (0, -3.94),
                (0.5, -2.62),
                (1.6, -0.64),
                (2.47, 0.72),
                (3.9, 0.26),
                (7, -0.55),
                (10, 0.38),
                (12.32, 0.56),
                (15.61, -1.17),
                (16.4, 0.36),
                (19.7, 0.5),
                (23.89, 1.16),
                (26.42, 1.43),
                (27.8, 0.7),
                (28.18, 0.05),
                (29.22, -0.41),
                (31.53, -1.39),
                (32.11, 0.55),
                (36, -0.59),
            ],
            t,
        )
    )[:, None]
    p = damp(p, 0.132)
    strings = (
        db(2.0) * band(stems["bass"], 37, 3060, 2)
        + db(1.7) * band(stems["cello"], 71, 4200, 2)
        + db(1.84) * band(stems["viola"], 127, 4920, 2)
        + db(2.71) * band(stems["violins"], 181, 5720, 2)
    )
    strings = eq(
        strings,
        (244, 0.90, -1.6),
        (766, 0.89, -0.87),
        (1720, 0.91, -1.98),
        (3220, 1.3, -1.2),
        (108, 0.93, 0.8),
    )
    strings = width(strings, 1.773)
    sf = [
        (0, -6.9),
        (1.8, -3.12),
        (2.97, -0.24),
        (4.1, -0.38),
        (6.1, -1.4),
        (7.81, -3.72),
        (8.56, -1.8),
        (10.86, -1.25),
        (12.34, -0.03),
        (14.8, -0.25),
        (15.76, -1.92),
        (16.55, -0.33),
        (18.69, 0.13),
        (20.78, 1.12),
        (22.7, 1.38),
        (24.5, 2.38),
        (26.15, 3.98),
        (27.58, 3.46),
        (27.94, 1.87),
        (28.57, 0.1),
        (29.59, -1.93),
        (31.46, -3.8),
        (32.01, -2.89),
        (34.11, -6.75),
        (36, -14.0),
    ]
    strings *= db(curve(sf, t) + 0.79)[:, None]
    skin = band(stems["brush"], 44, 6740) * db(6.7)
    skin = eq(skin, (183, 0.95, -1.2), (3120, 1.0, -2.6))
    # One intimate room and a larger, slowly decaying hall beyond it.
    small = room_impulse(1511, 1.22, 0.012)
    hall = room_impulse(938, 2.58, 0.024)
    near = space(p + 0.6 * skin, small, -13.1, 0.763)
    far = space(strings, hall, -8.17, 0.634) + space(p, hall, -11.6, 0.712)
    far += space(skin, hall, -11.2)
    far = width(far, 1.11)
    mix = p + strings + skin + near + far
    # Subtle widening on the high notes as the picture opens out.
    mid = mix.mean(axis=1)
    expand = curve(
        [
            (0, 0.97),
            (7, 0.97),
            (12, 1.028),
            (16, 1.03),
            (24, 1.125),
            (27, 1.134),
            (29, 1.021),
            (32, 1.0),
            (36, 1.0),
        ],
        t,
    )
    mix = mid[:, None] + (mix - mid[:, None]) * expand[:, None]
    inspect(
        {
            "piano bus": p,
            "bow bus": strings,
            "pulse": skin,
            "room": near,
            "hall": far,
            "premaster": mix,
        }
    )
    return mix


def loudness(y):
    return pyloudnorm.Meter(SR).integrated_loudness(y)


def true_peak(y):
    return np.max(np.abs(signal.resample_poly(y, 4, 1, axis=0, window=("kaiser", 9.0))))


def master(mix):
    t = tvec(N)
    mix = eq(mix, (164, 0.92, -0.96), (520, 0.785, -0.89), (2280, 0.74, 0.24), (5110, 0.82, 1.65))
    mix = filt(mix, 31, "highpass", 2)
    # Keep the low register stable and central.
    m = mix.mean(axis=1)
    side = filt((mix[:, 0] - mix[:, 1]) * 0.5, 106, "highpass", 2)
    mix = np.column_stack((m + side, m - side))
    fade = smooth(t / 0.071) * smooth((35.942 - t) / 1.973)
    mix *= fade[:, None]
    # Gentle glue ahead of the peak stage. Preserve the long crescendos.
    power = np.mean(mix**2, axis=1)
    env = signal.fftconvolve(power, signal.windows.hann(ns(0.218)), mode="same") / (0.109 * SR)
    level = 10 * np.log10(1.0e-14 + np.maximum(0.0, env))
    gain = -0.148 * np.logaddexp(0, (level + 10.91) / 1.83) * 1.83
    mix *= db(gain)[:, None]
    target = -17.0
    limit = db(-1.56)
    mix *= db(target - loudness(mix))
    peak = abs(mix).max()
    log(f"Unbounded sample peak {to_db(peak):.3f} dBFS")
    # Stereo-linked gain anticipates each exceptional felt impact by 5 ms,
    # then releases in two stages. The paths are identical below threshold.
    from scipy.ndimage import maximum_filter1d, uniform_filter1d

    peak_curve = abs(mix).max(axis=1)
    drive = 1.0

    def limit_signal(drive):
        x = peak_curve * drive / limit
        attenuation = np.maximum(0.0, to_db(x))
        fast = maximum_filter1d(attenuation, ns(0.022), origin=ns(0.005))
        fast = uniform_filter1d(fast, ns(0.010))
        slow = maximum_filter1d(attenuation, ns(0.107), origin=ns(0.041))
        slow = uniform_filter1d(slow, ns(0.024))
        gain = np.maximum(fast, 0.427 * slow)
        return mix * (drive * db(-gain))[:, None], gain

    for _ in range(3):
        y, gr = limit_signal(drive)
        drive *= db(target - loudness(y))
    pk = to_db(true_peak(y))
    if pk > -1.50:
        y *= db(-1.54 - pk)
    log(f"Peak reduction {gr.max():.2f} dB, >1dB on {100 * np.mean(gr > 1):.2f}% of the score")
    log(
        f"Final {loudness(y):.3f} LUFS, {to_db(abs(y).max()):.3f} dBFS, {to_db(true_peak(y)):.3f} dBTP"
    )
    return y


def write24(path, y):
    # Little-endian packed PCM, TPDF at the quantizer, digital black at the end.
    assert y.shape == (N, 2) and np.isfinite(y).all() and np.abs(y).max() < 1.0
    r = np.random.default_rng(57303264)
    dither = r.random(y.shape) - r.random(y.shape)
    dither *= np.any(y != 0, axis=1)[:, None]
    ints = np.rint(y * 8388608 + dither).astype("<i4")
    packed = ints.view("u1").reshape(-1, 4)[:, :3].copy()
    # WAVE_FORMAT_EXTENSIBLE lets video tools see the front-left / front-right
    # speaker mask explicitly. The standard PCM subformat GUID follows it.
    fmt = struct.pack("<HHIIHHHHI", 0xFFFE, 2, SR, 6 * SR, 6, 24, 22, 24, 3)
    fmt += bytes.fromhex("0100000000001000800000aa00389b71")
    with path.open("wb") as w:
        w.write(struct.pack("<4sI4s4sI", b"RIFF", 60 + packed.nbytes, b"WAVE", b"fmt ", len(fmt)))
        w.write(fmt)
        w.write(struct.pack("<4sI", b"data", packed.nbytes))
        w.write(packed.tobytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remix", action="store_true", help="Reuse locally rendered dry parts")
    parser.add_argument("--out", type=Path, default=Path("score.wav"))
    args = parser.parse_args()
    saved = TMP / "stems.npz"
    if args.remix:
        with np.load(saved) as z:
            stems = dict(z)
    else:
        stems = record()
        np.savez(saved, **stems)
    inspect(stems)
    premaster = bus_mix(stems)
    y = master(premaster)
    write24(args.out, y)
    log(f"{args.out}  {len(y):,} stereo frames")


if __name__ == "__main__":
    main()
