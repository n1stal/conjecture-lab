#!/usr/bin/env python3
"""Check the deliverable's audio format, playback sync, levels and downmix."""

import hashlib
import re
import subprocess
import sys
import wave
from pathlib import Path

import numpy as np
import pyloudnorm as pyln
from scipy import signal
from scipy.io.wavfile import read

p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("score.wav")
with wave.open(str(p), "rb") as w:
    assert w.getparams()[:5] == (2, 3, 48000, 1728000, "NONE"), w.getparams()
    print(
        f"{w.getnchannels()} channels, {w.getsampwidth() * 8} bits, "
        f"{w.getframerate()} Hz, {w.getnframes()} frames, "
        f"{w.getnframes() / w.getframerate():.6f} seconds."
    )
sr, pcm = read(p)
audio = pcm.astype(float) / 2147483648
assert pcm.shape == (1728000, 2) and np.isfinite(audio).all()
assert np.abs(audio).max() < 1 and np.all(pcm[-2400:] == 0)
meter = pyln.Meter(sr)


def db(x):
    return 20 * np.log10(max(1.0e-10, float(x)))


def lufs(y):
    return meter.integrated_loudness(y)


def peak(y):
    return db(np.max(np.abs(y)))


def measure(x):
    mid = x.mean(axis=1)
    stereo = lufs(x)
    downmix = lufs(np.column_stack([mid, mid]))
    corr = np.corrcoef(x.T)[0, 1]
    return stereo, peak(x), downmix - stereo, corr


def print_metrics(t, x):
    i, p, delta, corr = measure(x)
    print(f"{t:>10} {i:8.2f} {p:8.2f} {delta:10.2f} {corr:9.3f}")
    assert abs(delta) < 1.50 and corr > 0.4


print("   time(s)     LUFS     dBFS   mono ΔLU      corr")
for i, cue in enumerate(np.split(audio, 9)):
    print_metrics(f"{4 * i}–{4 * (i + 1)}", cue)
print_metrics("full", audio)
actual = peak(signal.resample_poly(audio, 4, 1, axis=0, window=("kaiser", 9.0)))
print(f"4× reconstructed peak {actual:.3f} dBTP")
print(f"Final 100 ms peak {peak(audio[-4800:]):.1f} dBFS")
assert -17.3 < lufs(audio) < -16.7 and -2.05 < actual < -1.49
assert peak(audio[-4800:]) < -76.0
assert abs(audio.mean(axis=0)).max() < 0.0001

# Cross-check with an independent EBU R128 implementation.
proc = subprocess.run(
    [
        "ffmpeg",
        "-hide_banner",
        "-nostats",
        "-i",
        str(p),
        "-af",
        "ebur128=peak=true:framelog=verbose",
        "-f",
        "null",
        "-",
    ],
    capture_output=True,
    check=True,
)
summary = proc.stderr.decode().split("Summary:")[-1]
for m in ("I:", "LRA:", "Peak:"):
    line = next(s.strip() for s in summary.splitlines() if s.lstrip().startswith(m))
    print("FFmpeg", line)
    val = float(re.search(r"-?[0-9]+\.[0-9]+", line).group())
    if m == "I:":
        assert abs(val + 17.0) < 0.3
    if m == "Peak:":
        assert val <= -1.5
print("SHA-256", hashlib.sha256(p.read_bytes()).hexdigest())
