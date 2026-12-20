# First Light

An original instrumental cue for the 36-second Conjecture Lab film. Align the first sample of `score.wav` with frame zero. The dawn breath, final decay and short tail of digital silence are part of the score.

The piano asks a question with four pitches, **D–E–A–B**. A whole step opens into a fourth, then another whole step. The cello takes it over as the rivers branch. At the crest the piano plays it an octave higher, while the bass moves G–G♯–A. The apparent resolution at 28 seconds leaves one more thought unfinished. The title gets the first D-major chord with D in the bass.

## Picture cues

| Seconds | Picture | Performance |
|---|---|---|
| 0–4 | Earth at dawn | Low open fifth, then four notes above a slowly rising bow |
| 4–8 | Curves | Bass steps down as the upper strings answer the piano |
| 8–12 | A question | Muted skin and the inner piano line give the four notes a pulse |
| 12–16 | Rivers and graph | The cello passes beneath a flowing triplet figure |
| 16–20 | Prism and 42 tests | The piano restates the cell over E minor as the accompaniment shifts from six notes to eight per two seconds |
| 20–24 | Flowers and lemniscates | Divided violas, brushes and overlapping inner lines |
| 24–28 | Discovery | High statement of the motif, chromatic bass lift and full ensemble |
| 28–32 | Chalk and ink | A final muted beat, B minor, then a soft compressed statement of the theme |
| 32–36 | Title | Open D major, lingering wood and strings, fade to silence |

## Reproduce

On Linux with Python 3.13, the venv module, g++ and FFmpeg, run `./render.sh`. It sets up a local virtual environment, installs the three pinned Python packages, compiles the instrument models, renders the cue and verifies the master before replacing `score.wav`. Only dependency installation needs network access. The render itself is offline.

With the environment in place, run `.venv/bin/python score.py` for a full render, `.venv/bin/python score.py --remix` to reuse the dry tracks after a mix change, or `.venv/bin/python verify.py` for the checks alone. The dry cache lives in `.tmp/stems.npz`. Render again after changes to the instruments or notes.

- **performance.py** contains every piano attack, pedal change, bow envelope and percussion gesture in picture seconds.
- **instruments.cpp** models slightly detuned piano strings with inharmonic modes and two decay rates. It also synthesizes each string player separately, with bow pressure, body resonances, pitch drift and vibrato.
- **score.py** adds the piano action, sympathetic vibration, bow hair noise, percussion, stereo reflections and hall decay. It masters the result and writes 24-bit PCM with triangular dither.
- **verify.py** checks format, frame count, four-second cues, mono compatibility, loudness, reconstructed peak and the end fade. FFmpeg independently measures EBU R128 levels.

All sounds, including the reverberation, are synthesized from oscillators, resonances and seeded noise. There are no voices, external recordings, samples, instrument libraries or third-party music.

## Reference render

| Property | Result |
|---|---|
| Format | Stereo WAV, 48,000 Hz, signed 24-bit PCM, left and right channel mask |
| Duration | 1,728,000 stereo frames, exactly 36.000000 seconds |
| Integrated loudness | −17.0 LUFS |
| Fourfold oversampled true peak | −1.557 dBTP |
| Loudness range | 8.1 LU |
| Stereo to mono change | −0.60 LU, with the mono average fed to both channels |
| End | Last 50 ms digitally silent |
| Environment | Linux x86-64, Python 3.13.3, g++ 14.2.0, FFmpeg 7.1.1 |
| SHA-256 | `cee7a1138ddb701a5b68e6bf63b84a0c35b05e89bb495583cb0daf82dc12b521` |

AAC-LC checks at 128, 192 and 256 kb/s all retained 36 seconds and −17.0 LUFS. The WAV is the master. Floating-point results may differ in the least significant bits on other platforms.
