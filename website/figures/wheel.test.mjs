import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { compareWheel, wheel, wheelSets } from './wheel.mjs'

// Independently enumerate the 64 masks with the hub in the high bit.
const masks = Array.from({ length: 64 }, (_, n) => n)
const corners = [...'ABCDE']
const letters = mask => [...corners, 'H'].filter((_, bit) => mask & (1 << bit))
const encode = set => [...set].reduce((n, v) => n | (1 << 'ABCDEH'.indexOf(v)), 0)
const ordered = e => [...e].sort().join('')
function induced(mask) {
  const edges = []
  for (const [i, a] of letters(mask).entries()) {
    for (const b of letters(mask).slice(i + 1)) {
      const gap = Math.abs(corners.indexOf(a) - corners.indexOf(b))
      if (b === 'H' || gap === 1 || gap === 4) edges.push(a + b)
    }
  }
  return edges.sort()
}

test('the wheel construction uses a different family from fixing a single spoke', () => {
  const paper = readFileSync(new URL(`../../papers/${wheel.id}/paper.tex`, import.meta.url), 'utf8')
  assert.match(paper, /sixteen subsets containing the hub\s+and at least three rim vertices/)
  const fixed = masks.filter(m => (m & 33) === 33)
  assert.equal(fixed.length, 16)
  assert.deepEqual(induced(33 & 31), []) // The bare rim fails against {H,A}.
  const hub = masks.filter(m => (m & 32) && letters(m & 31).length >= 3)
  assert.deepEqual([3, 4, 5].map(k => hub.filter(m => letters(m & 31).length === k).length), [10, 5, 1])
  assert.deepEqual(wheelSets.slice(0, 16).map(encode).sort((a, b) => a - b), hub)
  assert.equal(wheelSets.length, 17)
  assert.equal(wheelSets[16], 'ABCDE')
  for (const set of wheelSets) assert.equal(ordered(set), letters(encode(set)).join(''))
})

test('all 136 pairs give exactly the wheel edges induced by their shared vertices', () => {
  let pairs = 0, spokes = 0
  for (const [i, a] of wheelSets.entries()) {
    for (const b of wheelSets.slice(i + 1)) {
      const common = encode(a) & encode(b)
      const expected = induced(common)
      const { vertices, shared } = compareWheel(a, b)
      assert.ok(expected.length > 0, `${a} and ${b}`)
      assert.deepEqual([...vertices].sort(), letters(common))
      assert.deepEqual(shared.map(ordered).sort(), expected)
      assert.deepEqual(compareWheel(b, a), { vertices, shared })
      if (shared[0].startsWith('H')) spokes++
      pairs++
    }
  }
  assert.equal(pairs, 136)
  assert.equal(spokes, 120)
  assert.deepEqual(compareWheel('HACD', 'ABCDE'), { vertices: ['A', 'C', 'D'], shared: ['CD'] })
  assert.deepEqual(compareWheel('HACD', 'HABE'), { vertices: ['H', 'A'], shared: ['HA'] })
})

test('the printed wheel and gallery plate mark the same edge and include all choices', () => {
  const html = wheel.workspace()
  for (const drawing of [html, wheel.plate()]) {
    assert.match(drawing, /data-wheel-mark="CD"/)
    assert.equal(drawing.match(/data-wheel-edge=/g).length, 10)
    assert.equal(drawing.match(/data-wheel-common/g).length, 3)
    assert.doesNotMatch(drawing, /undefined|NaN|Infinity|<script/)
  }
  assert.match(html, /<fieldset[^>]*disabled>/)
  assert.equal(html.match(/<option /g).length, 34)
  assert.deepEqual([...html.matchAll(/<li>.*?<span>([A-EH]+)<\/span><\/li>/gs)].map(m => m[1]), wheelSets)
  assert.match(wheel.foot, /17 of 64/)
})
