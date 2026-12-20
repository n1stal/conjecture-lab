// A companion to First Light. The clock belongs to the audio device. Scrolling
// opens the orchestration without speeding up or rewinding a player's phrase.
const turn = Math.PI * 2
const frequency = key => 440 * 2 ** ((key - 69) / 12)
const clamp = (x, min = 0, max = 1) => Math.min(max, Math.max(min, Number(x) || 0))
const smooth = x => x * x * (3 - 2 * x)

function random(seed) {
  return () => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
    return seed / 2147483648 - 1
  }
}

// The four voices move independently. Each scene visits the same tonal
// centres by a different path, so the end of one can overlap the next.
const chords = [
  [43, 50, 59, 64], [42, 50, 57, 62], [35, 47, 54, 62], [40, 47, 55, 62],
  [33, 45, 52, 59], [38, 45, 54, 62], [43, 50, 57, 62], [38, 50, 57, 66],
]
const movements = [
  [0, 1, 2, 4, 0, 3, 6, 5],
  [2, 0, 5, 4, 2, 1, 3, 6],
  [3, 0, 2, 4, 6, 1, 2, 5],
  [5, 0, 4, 2, 3, 6, 4, 7],
]

// Seconds after the bow touches the string, MIDI key and touch. The opening
// D–E–A–B returns in fragments with progressively more room between them.
const phrases = [
  [[.36,62,1], [1.71,64,.78], [3.23,69,.96], [5.47,71,.65]],
  [[.64,69,.72], [2.78,64,.5], [3.97,66,.64], [6.9,57,.43]],
  [[1.82,59,.64], [2.56,62,.44], [5.03,64,.54]],
  [[2.3,69,.59], [4.73,64,.39]],
  [[.27,57,.52], [.47,62,.69], [2.39,64,.59], [4.29,69,.69], [5.34,71,.5]],
  [[1.04,74,.56], [3.71,71,.47], [5.08,69,.4]],
  [[3.17,64,.51], [4.85,62,.41]],
  [[.73,54,.5], [.91,57,.38], [1.07,62,.6], [4.66,69,.42]],
  [[2.14,71,.55], [2.81,69,.37], [5.38,64,.56]],
  [[.82,57,.58], [3.63,62,.48]],
  [[1.67,62,.6], [3.01,64,.48], [5.84,59,.42]],
]

// Short mono instrument bodies are synthesized once and shared across notes.
// The damped sinusoidal recurrence keeps the work off the real-time thread.
const rate = 16000
function mode(samples, hz, amplitude, decay, phase) {
  const w = turn * hz / rate
  const r = Math.exp(-1 / (decay * rate))
  const a = 2 * r * Math.cos(w), b = r * r
  let past = amplitude * Math.sin(phase - w) / r, now = amplitude * Math.sin(phase)
  const n = Math.min(samples.length, Math.ceil(8 * decay * rate))
  for (let i = 0; i < n; i++) {
    samples[i] += now
    const next = a * now - b * past
    past = now
    now = next
  }
}

function instrument(ctx, key, glass) {
  const rng = random(key * 29)
  const f = frequency(key)
  const buffer = ctx.createBuffer(1, rate * (glass ? 6 : 5), rate)
  const data = buffer.getChannelData(0)
  if (glass) {
    // Split modes of a thin ringing rim, softer and less harmonic higher up.
    for (const [ratio, weight, decay] of [
      [1,.49,1.25], [1.0021,.31,1.14], [2.008,.31,.52],
      [2.756,.134,.28], [3.98,.122,.21], [5.406,.068,.14], [8.933,.032,.078],
    ]) mode(data, f * ratio, weight, decay, rng() * .5)
    // Secondary modes arrive just after the initial contact.
    for (const ratio of [2.01, 4.02, 2.996, 5.981, 7.96]) {
      const start = Math.floor(rate * (.036 + .035 * rng()))
      mode(data.subarray(start), f * ratio, .125 / Math.sqrt(ratio), .065, 0)
    }
  } else {
    // A felt hammer at about 1/8 string length. The bridge couples a fast
    // initial decay to a slightly detuned, longer after-ring.
    const strike = .12 + .009 * rng()
    const stiffness = .00014 + .00000028 * (key - 47) ** 2
    for (let h = 1; h <= 16; h++) {
      const hz = h * f * Math.sqrt((1 + stiffness * h*h) / (1 + stiffness))
      if (hz > 5400) break
      const contact = Math.sin(Math.PI * h * strike) / Math.sin(Math.PI * strike)
      const weight = contact * (1 + .1*rng()) / (h ** 1.57 * Math.sqrt(1 + (hz / 1670) ** 4))
      const decay = 1.56 * (220 / f) ** .4 / h ** .46
      const phase = rng() * 1.3
      mode(data, hz, .43 * weight, decay * .24, phase)
      mode(data, hz * .99952, .33 * weight, decay, phase + .11)
      mode(data, hz * 1.00066, .24 * weight, decay * .86, phase - .14)
    }
    for (const hz of [117, 207, 375, 640]) mode(data, hz, .048, .042, rng())
  }
  const attack = rate * (glass ? .0065 : .0078)
  let felt = 0
  for (let i = 0; i < data.length; i++) {
    if (i < rate * .07) {
      felt += .45 * (rng() - felt)
      data[i] += felt * (glass ? .028 : .055) * (1 - i / (rate * .07)) ** 3
    }
    const edge = Math.min(i / attack, (data.length - 1 - i) / (.21 * rate), 1)
    data[i] *= smooth(edge)
  }
  return buffer
}

// Sparse, asymmetric early reflections give the hammers a place in the room.
// The diffuse stereo field loses its upper frequencies sooner than its lows.
function chamber(ctx) {
  const sr = ctx.sampleRate
  const level = .015 * Math.sqrt(48000 / sr)
  const impulse = ctx.createBuffer(2, Math.ceil(.54 * sr), sr)
  for (let side = 0; side < 2; side++) {
    const data = impulse.getChannelData(side)
    const rng = random(1423 + 411 * side)
    const fast = Math.exp(-1 / (.33 * sr)), slow = Math.exp(-1 / (.61 * sr))
    const bright = 1 - Math.exp(-turn * 3850 / sr), dark = 1 - Math.exp(-turn * 850 / sr)
    let treble = 1, body = 1, high = 0, low = 0
    for (let i = Math.floor(.034 * sr); i < data.length; i++) {
      high += bright * (rng() - high)
      low += dark * (high - low)
      const onset = Math.min(1, (i / sr - .034) / .062, (data.length - i - 1) / (.12 * sr))
      data[i] = onset * ((high - low) * treble + low * body) * level
      treble *= fast
      body *= slow
    }
    for (const [at, amp] of [[.016,.18], [.029,-.134], [.049,.11], [.071,.092], [.113,-.066]]) {
      data[Math.floor(sr * (at + .0045 * rng()))] += amp
    }
  }
  return impulse
}

function ensemble(ctx) {
  const rng = random(2765)
  const gain = (level, to) => {
    const node = ctx.createGain()
    node.gain.value = level
    node.connect(to)
    return node
  }
  const filter = (type, cutoff, q, to) => {
    const node = ctx.createBiquadFilter()
    node.type = type
    node.frequency.value = cutoff
    node.Q.value = q
    node.connect(to)
    return node
  }
  const pan = (value, to) => {
    const node = ctx.createStereoPanner()
    node.pan.value = clamp(value, -1, 1)
    node.connect(to)
    return node
  }

  const master = gain(0, ctx.destination)
  const limiter = ctx.createWaveShaper()
  // Keep the normal range linear. Round off only piled-up gestures.
  limiter.curve = Float32Array.from({ length: 2049 }, (_, i) => {
    const x = (i - 1024) / 1024
    return Math.abs(x) < .44 ? x : Math.sign(x) * (.44 + .32 * Math.tanh((Math.abs(x) - .44) / .32))
  })
  limiter.connect(master)
  const mix = filter('highpass', 34, -.8, gain(1.14, limiter))
  const room = ctx.createConvolver()
  room.normalize = false
  room.buffer = chamber(ctx)
  const reverbPan = pan(0, mix)
  room.connect(gain(.73, reverbPan))
  // Four all-pass delays extend the short impulse without a long convolution.
  let tail = room
  for (const [delay, feedback] of [[.0413,.53], [.0691,.57], [.1373,.62], [.2141,.64]]) {
    const echo = ctx.createDelay(.25)
    echo.delayTime.value = delay
    const sum = ctx.createGain()
    tail.connect(echo)
    echo.connect(gain(feedback, echo))
    tail.connect(gain(-feedback, sum))
    echo.connect(gain(1 - feedback * feedback, sum))
    tail = sum
  }
  tail.connect(filter('lowpass', 2950, -2, gain(.76, reverbPan)))
  const send = filter('highpass', 130, -1.5, room)
  const bus = amount => {
    const dry = gain(1, mix)
    dry.connect(gain(amount, send))
    return dry
  }
  const keys = bus(.49), rim = bus(.95), hall = bus(.69)
  const colour = filter('lowpass', 1180, -2.5, hall)
  const strings = gain(.9, colour)
  const upper = gain(.15, rim)
  const bodies = new Map()
  function strike(at, key, touch, position, glass = false) {
    const root = glass ? 69 : key < 53 ? 48 : key < 61 ? 57 : key < 69 ? 65 : 73
    if (!bodies.has(root)) bodies.set(root, instrument(ctx, root, glass))
    const note = ctx.createBufferSource()
    note.buffer = bodies.get(root)
    note.playbackRate.value = 2 ** ((key - root + .006*rng()) / 12)
    const level = touch * (glass ? .074 : .086) * 2 ** ((62 - key) / 42)
    note.connect(gain(level, pan(position, glass ? rim : keys)))
    note.start(at)
  }

  // Three string desks, each with a distinct bow position and body spectrum.
  const players = [0, 1, 2].map(desk => {
    const real = new Float32Array(19), imaginary = new Float32Array(19)
    for (let h = 1; h < real.length; h++) {
      const phase = 2.2 * rng()
      const position = .41 + .035 * desk
      const power = (.84 + .16 * Math.abs(Math.sin(position * h))) * (1 + .15*rng()) / h ** (1.17 + .085*desk)
      real[h] = power * Math.cos(phase)
      imaginary[h] = power * Math.sin(phase)
    }
    return ctx.createPeriodicWave(real, imaginary, { disableNormalization: true })
  })
  function bow(start, duration, key, level, desk, position, offset, to = strings) {
    const voice = ctx.createOscillator()
    voice.setPeriodicWave(players[desk])
    voice.frequency.value = frequency(key)
    const envelope = gain(0, pan(position, to))
    voice.connect(envelope)
    const vibrato = 4.1 + .39 * desk + .23 * rng(), phase = turn * rng()
    const pitch = new Float32Array(Math.ceil(duration * 48))
    const weight = new Float32Array(pitch.length)
    for (let i = 0; i < pitch.length; i++) {
      const t = duration * (i / (pitch.length - 1))
      const pressure = smooth(clamp(t / 2.27)) * smooth(clamp((duration - t) / 3.28))
      const wrist = Math.sin(turn * vibrato * t + phase + .64*Math.sin(1.43*t))
      pitch[i] = offset + 2.4*Math.sin(t * .81 + phase) + (3.4 + 1.5*desk) * pressure * wrist - 8*Math.exp(-5*t)
      weight[i] = level * pressure * (.88 + .09*Math.sin(t * 1.34 + phase) + .03*Math.sin(5.2*t))
    }
    voice.detune.setValueCurveAtTime(pitch, start, duration)
    envelope.gain.setValueCurveAtTime(weight, start, duration)
    voice.start(start)
    voice.stop(start + duration)
  }

  // Two bands from a single noise source give scrolling and holding
  // distinct textures, like a bow moving across a string.
  const wind = ctx.createBufferSource()
  wind.buffer = ctx.createBuffer(1, 4 * rate, rate)
  const noise = wind.buffer.getChannelData(0)
  for (let i = 0; i < noise.length; i++) noise[i] = rng()
  wind.loop = true
  const drift = pan(0, hall)
  const breath = gain(0, drift)
  const air = filter('bandpass', 310, .71, breath)
  const spray = gain(0, drift)
  const glint = filter('bandpass', 1500, 1.25, spray)
  wind.connect(air)
  wind.connect(glint)
  wind.start()

  // The bass lift from First Light, G–G♯–A, follows the passage at .31
  // in either direction. A stationary page leaves the bass line alone.
  const passing = gain(0, hall)
  const bass = ctx.createOscillator()
  bass.frequency.value = frequency(31)
  bass.setPeriodicWave(players[0])
  bass.connect(passing)
  bass.start()

  let bar = 0, scene = 0, next = 0, wake, due = 0, lastControl = -1, active = false
  const last = new Map()
  const pending = []
  function perform() {
    const at = Math.max(next, ctx.currentTime + .028)
    const duration = [8.6, 9.2, 8.3, 10.1][bar % 4]
    const harmony = movements[scene][bar % 8]
    const chord = chords[harmony]
    const phrase = phrases[bar % phrases.length]
    for (let i = 0; i < 3; i++) {
      const level = [.034, .024, .019][i]
      const start = at + i * .29 + .025 * rng()
      bow(start, duration + 2.6, chord[i], level, i, -.15 - i*.14, -2.7 + rng())
      bow(start + .19, duration + 2.52, chord[i], level * .83, (i+1) % 3, .11 + i*.14, 3.2 + rng())
    }
    // Two violas trade the top line, an octave of harmonics above them.
    const reply = [62, 64, 59, 64, 62, 64, 69, 64][harmony]
    bow(at + .6, duration * .69 + 1.65, chord[3], .019, 2, -.47, -1.6)
    bow(at + duration*.52, duration*.48 + 2.1, reply, .018, 2, .46, 1.7)
    bow(at, duration + 2.7, chord[2] + 12, .016, 2, .49, -1.6, upper)
    bow(at + .47, duration + 2.38, chord[1] + 24, .013, 2, -.53, 2.1, upper)
    pending.push([at + .039, chord[0] + (chord[0] < 40 ? 12 : 0), bar ? .39 : .66, -.15])
    if (!bar) pending.push([at + .108, 50, .41, -.07])
    for (const [when, key, weight] of phrase) {
      const t = at + when + .032 * rng()
      pending.push([t, key, weight, .063 + (key - 62) * .017])
      if (scene === 2 && weight > .56) pending.push([t + .53, key - 12, weight * .29, -.23])
    }
    if (scene === 1 || scene === 3) pending.push([at + duration * .61, chord[3] + 12, .27, -.34, true])
    else if (bar % 3 !== 2) pending.push([at + duration * .86, reply + 12, .25, -.53, true])
    pending.sort((a, b) => a[0] - b[0])
    bar++
    next = at + duration
  }

  // Generate a new instrument body only as its first entrance approaches.
  // One alarm for the next event also covers readers who have paused motion.
  function schedule() {
    if (!active) return
    const t = ctx.currentTime
    if (t + .22 >= next) perform()
    while (pending.length && pending[0][0] <= t + .22) {
      const note = pending.shift()
      if (note[0] >= t - .08) strike(...note)
    }
    due = (pending[0]?.[0] ?? next) - .22
    clearTimeout(wake)
    wake = setTimeout(schedule, Math.max(60, (due - t) * 1000))
  }

  function update({ time = 0, journey, energy, burst, pan, scene: index }) {
    const t = ctx.currentTime
    scene = Math.round(clamp(index, 0, 3))
    if (t >= due || !wake) schedule()
    if (t - lastControl < .033) return
    lastControl = t
    const path = clamp(journey), speed = clamp(energy), split = clamp(burst)
    const passage = Math.exp(-(((path - .31) / .123) ** 2))
    const lift = smooth(clamp((path - .19) / .24))
    const azimuth = .36 * clamp(pan, -1, 1) + .06 * Math.sin(clamp(time, 0, 1e9) * .23)
    drift.pan.setTargetAtTime(azimuth, t, .19)
    reverbPan.pan.setTargetAtTime(-.36 * azimuth, t, .33)
    air.frequency.setTargetAtTime(157 + 266 * speed + 125 * passage, t, .18)
    breath.gain.setTargetAtTime(.002 + .019 * speed + .007 * passage, t, .16)
    glint.frequency.setTargetAtTime(720 + 1380 * split, t, .12)
    spray.gain.setTargetAtTime(.006 * split + .002 * speed, t, .11)
    bass.frequency.setTargetAtTime(frequency(31 + 2 * lift), t, .12)
    passing.gain.setTargetAtTime(.036 * passage * Math.sqrt(speed), t, .135)
    strings.gain.setTargetAtTime(.86 + .12 * path + .12 * speed + .08 * split, t, .45)
    colour.frequency.setTargetAtTime(1160 + 320 * path + 620 * speed + 720 * split, t, .28)
    upper.gain.setTargetAtTime(.14 + .21 * path + .29 * speed + .43 * split, t, .32)
  }

  function brush(at, position, cutoff, length, level) {
    const source = ctx.createBufferSource()
    source.buffer = wind.buffer
    const cloth = gain(0, pan(position, hall))
    const resonance = filter('bandpass', cutoff, 1.7, cloth)
    source.connect(resonance)
    resonance.frequency.exponentialRampToValueAtTime(cutoff * 1.45, at + length)
    const shape = [0,.9,1,.75,.41,.24,.14,.08,.04,.019,0]
    cloth.gain.setValueCurveAtTime(Float32Array.from(shape, value => level * value), at, length)
    source.start(at, 1 + .68 * rng(), length)
  }

  let variation = 0
  function ping(kind, position) {
    const now = ctx.currentTime
    const gap = { material: .43, discover: 1.55, scatter: .84, select: .49 }[kind]
    if (!gap || now - (last.get(kind) ?? -10) < gap) return
    last.set(kind, now)
    const at = now + .009, x = clamp(position, -1, 1) * .48
    if (kind === 'material') {
      const key = [62, 69, 64, 71, 59, 64, 57, 69][variation++ % 8]
      brush(at, x, 1070, .17, .013)
      strike(at, key, .63, x, true)
      strike(at + .092, key + 12, .27, -.37*x, true)
    } else if (kind === 'discover') {
      const [a, b, c] = [[50,62,69], [47,59,64], [52,64,69], [50,66,74]][scene]
      strike(at, a, .65, -.19)
      strike(at + .13, b, .63, x)
      strike(at + .49, c, .52, .25, true)
      bow(at, 5.2, c, .01, 2, -.38, 1.4, rim)
    } else if (kind === 'scatter') {
      const fragments = [71, 76, 69, 81, 74, 66]
      brush(at, x, 1580, .29, .025)
      strike(at, 45, .34, x * .26)
      for (let i = 0; i < fragments.length; i++) {
        const delay = i * (.038 + i * .016) + .007 * rng()
        strike(at + delay, fragments[i], .45 - i*.051, .34*x + .69*Math.sin(i * 2.45), true)
      }
    } else if (kind === 'select') {
      brush(at, x, 375, .44, .022)
      strike(at, 50, .49, x)
      strike(at + .083, 57, .41, x*.54)
      strike(at + .34, 64, .37, -x, true)
    }
  }

  function play(frame) {
    if (active) return
    active = true
    lastControl = -1
    update(frame)
    master.gain.setTargetAtTime(1, ctx.currentTime, .042)
  }
  function quiet() {
    active = false
    clearTimeout(wake)
    wake = 0
    master.gain.setTargetAtTime(0, ctx.currentTime, .012)
  }
  return { play, quiet, update, ping }
}

// A silent controller is safe to construct even when Web Audio is unavailable.
// Only the explicit enable call may allocate an audio device.
export function createSound() {
  let ctx, band, frame = {}, stop, waiting, revision = 0
  let enabled = false, paused = false, disposed = false

  function close() {
    revision++
    enabled = false
    clearTimeout(stop)
    band?.quiet()
    ctx?.close().catch(() => {})
    ctx = band = waiting = null
  }
  function mute() {
    clearTimeout(stop)
    band?.quiet()
    // Let the master finish fading before freezing the audio clock.
    if (ctx) stop = setTimeout(() => {
      if (!enabled || paused) ctx?.suspend().catch(() => {})
    }, 86)
  }
  async function activate(id) {
    try {
      await ctx.resume()
      if (revision !== id) return false
      enabled = true
      if (paused) mute()
      else {
        band ??= ensemble(ctx)
        band.play(frame)
      }
      return true
    } catch {
      if (revision === id) close()
      return false
    }
  }
  function resume() {
    if (waiting) return waiting
    clearTimeout(stop)
    const attempt = activate(++revision)
    waiting = attempt
    attempt.then(() => { if (waiting === attempt) waiting = null })
    return attempt
  }
  async function enable() {
    if (disposed) return false
    if (ctx?.state === 'closed') close()
    if (!ctx) {
      const Context = globalThis.AudioContext ?? globalThis.webkitAudioContext
      if (!Context) return false
      try { ctx = new Context() }
      catch { return false }
    }
    return resume()
  }
  function disable() {
    revision++
    waiting = null
    enabled = false
    mute()
  }
  function suspend(value) {
    if (paused === Boolean(value)) return
    paused = Boolean(value)
    if (enabled) {
      if (paused) mute()
      else void resume()
    }
  }
  function update(values) {
    frame = values
    if (enabled && !paused && !waiting) band?.update(frame)
  }
  function ping(kind, pan = 0) {
    if (enabled && !paused && !waiting) band?.ping(kind, pan)
  }
  function dispose() {
    disposed = true
    close()
  }
  return { enable, disable, update, ping, suspend, dispose }
}
