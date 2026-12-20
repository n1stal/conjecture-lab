import { test } from 'node:test'
import assert from 'node:assert/strict'
import { createSound } from './sound.mjs'

// Stub only the device boundary. None of these cases should start synthesis.
function device(t, Context) {
  for (const key of ['AudioContext', 'webkitAudioContext']) {
    const original = Object.getOwnPropertyDescriptor(globalThis, key)
    t.after(() => {
      if (original) Object.defineProperty(globalThis, key, original)
      else delete globalThis[key]
    })
    Object.defineProperty(globalThis, key, { value: Context, configurable: true })
  }
}

test('the sound control stays usable without Web Audio', async t => {
  device(t, undefined)
  const sound = createSound()
  assert.equal(await sound.enable(), false)
  sound.disable()
  sound.dispose()
})

test('rendering, gestures and visibility changes cannot open an audio device', async t => {
  let attempts = 0
  device(t, class {
    constructor() { attempts++; throw Error('Audio unavailable') }
  })
  const sound = createSound()
  sound.update({ time: 12, scene: 1, journey: .31, burst: 1, energy: .9, pan: -1 })
  sound.ping('discover', .3)
  sound.suspend(true)
  sound.suspend(false)
  assert.equal(attempts, 0)
  assert.equal(await sound.enable(), false)
  sound.dispose()
  assert.equal(await sound.enable(), false)
  assert.equal(attempts, 1)
})

test('a refused start closes the device and allows an explicit retry', async t => {
  let starts = 0, closed = 0
  device(t, class {
    async resume() { starts++; throw Error('Playback denied') }
    async close() { closed++ }
  })
  const sound = createSound()
  assert.equal(await sound.enable(), false)
  assert.equal(closed, 1)
  assert.equal(await sound.enable(), false)
  sound.dispose()
  assert.equal(starts, 2)
  assert.equal(closed, 2)
})

test('a late audio activation cannot override mute or disposal', async t => {
  const opening = Promise.withResolvers()
  let starts = 0, closed = 0
  device(t, class {
    resume() { starts++; return opening.promise }
    async close() { closed++ }
  })
  const sound = createSound()
  const a = sound.enable(), b = sound.enable()
  sound.disable()
  sound.suspend(true)
  sound.suspend(false)
  opening.resolve()
  assert.equal(await a, false)
  assert.equal(await b, false)
  assert.equal(starts, 1)
  assert.equal(closed, 0)
  sound.dispose()
  sound.dispose()
  assert.equal(closed, 1)
})

test('visibility cannot resume a device that was switched off during a pause', async t => {
  let starts = 0
  device(t, class {
    async resume() { starts++ }
    async close() {}
  })
  const sound = createSound()
  sound.suspend(true)
  assert.equal(await sound.enable(), true)
  sound.disable()
  sound.suspend(false)
  assert.equal(starts, 1)
  sound.dispose()
})
