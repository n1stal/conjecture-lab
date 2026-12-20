import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { test } from 'node:test'
import evidence from './evidence.json' with { type: 'json' }
import { barWidth, budgetFormula, budgetSummary, cumulative, intervals, renderStudy, trials } from './index.mjs'

// Restore the three original files byte for byte. Hashes from the study's
// SHA256SUMS at 777d8d5181e3e06701e17c97fccd930e4a53c015.
const sha256 = value => createHash('sha256').update(value).digest('hex')
const csv = (header, rows) => [header, ...rows.map(row => row.join(',')), ''].join('\n')

test('the notebook uses the archived release, model and stream measurements', () => {
  assert.equal(sha256(JSON.stringify(evidence.release, null, 2) + '\n'),
    'c86719af67188f4b728a7cd07e3b6a26106345525e60c5b83eb042c96fb3abf5')
  assert.equal(sha256(csv('arm,source,bytes_per_copy,gross_two_copy_saving,train400_bpt,dev400_bpt', evidence.models)),
    'f53797b0d196cb8c4859b0fc2665e36fd802b346badc6e3e2dcdfb7193f0fe36')
  assert.equal(sha256(csv('end_exclusive,paid_bits,control_bytes,gate_bytes,arm1_bytes', evidence.emitted)),
    '46c881018bce57804ff4c2b026078705ffe196970e531b396062ba137932b65e')
})

test('the storage comparison charges both copies, including for the larger model', () => {
  const { archive, compressor, comp9, archive9, arguments: args } = evidence.release
  assert.deepEqual(compressor.weights, archive.weights)
  const score = comp9.bytes + archive9.bytes + args.bytes
  assert.equal(score, 92_377_889)
  const needed = Math.ceil(score / 100)
  assert.equal(needed, 923_779)
  assert.equal(barWidth(needed), '92.3779%')
  assert.deepEqual(trials.map(t => barWidth(t.saved)), ['98.8976%', '23.3816%', '0.4144%'])
  for (const [i, trial] of trials.entries()) {
    assert.equal(trial.saved, evidence.models[i][3])
    assert.equal(trial.margin, trial.saved - needed)
  }
  assert.deepEqual(trials.map(t => t.margin), [65_197, -689_963, -927_923])
  assert.match(budgetSummary(trials[0]), /^65,197 bytes left/)
  assert.match(budgetSummary(trials[1]), /^689,963 bytes short/)
  assert.equal(budgetFormula(trials[2]), '2 × (3,223,848 − 3,225,920) = −4,144 B')
})

test('each text interval reconciles with the cumulative comparison after subtracting metadata', () => {
  assert.equal(cumulative.length, 11)
  assert.deepEqual(intervals.map(d => d.extra), [1469, 1422, 1159, 852, 931, 1073, 1044, 1001, 1023, 1050, 963])
  for (const [i, row] of cumulative.entries()) {
    assert.equal(row.start, 15_282_095)
    assert.equal(intervals[i].start, i ? cumulative[i - 1].end : row.start)
    assert.equal(intervals[i].end, row.end)
    for (const key of ['size', 'control', 'arm1', 'extra']) {
      assert.equal(row[key], intervals[i][key] + (cumulative[i - 1]?.[key] ?? 0))
    }
  }
  assert.equal(cumulative.find(d => d.end === 17_500_000).extra, 9_974)
  assert.deepEqual(cumulative.at(-1), {
    start: 15_282_095, end: 18_000_000, size: 2_717_905, control: 301_271, arm1: 313_258, extra: 11_987,
  })
})

test('the separate gate trial changes sign when initial metadata is excluded', () => {
  const start = evidence.emitted.find(([end]) => end === 15_282_095)
  const final = evidence.emitted.at(-1)
  const gateMinusControl = ([, , control, gate]) => gate - control
  assert.equal(gateMinusControl(final), -4)
  assert.equal(gateMinusControl(final) - gateMinusControl(start), 11)
})

test('static HTML preserves the study limits, original data and each measured window', () => {
  const html = renderStudy()
  assert.match(html, /Closed without a full run/)
  assert.match(html, /href="\/notebooks\/"/)
  assert.match(html, /\/777d8d5181e3e06701e17c97fccd930e4a53c015\/evidence\/traces\/emitted\.csv/)
  assert.match(html, /<td>301,271<\/td><td>313,258<\/td><td>\+11,987<\/td><td>\+963<\/td>/)
  assert.equal(html.match(/<th scope="row">/g).length, intervals.length)
  assert.doesNotMatch(html, /\b(?:undefined|NaN|Infinity)\b/)
})
