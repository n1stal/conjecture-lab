import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { bases, compare, covers, duffus, frequencies, ideals, threshold } from './duffus.mjs'
import { renderFigure, renderThumbnail } from './index.mjs'

test('the Duffus–Sands example has exactly the nine ideals and thirteen covers in the drawing', () => {
  const paper = readFileSync(new URL(`../../papers/${duffus.id}/paper.tex`, import.meta.url), 'utf8')
  assert.match(paper, /nine ideals have filter sizes \$5,5,5,1\$/)
  assert.ok(paper.includes('3q^8-4q^7+1=0'))
  assert.deepEqual(ideals, [0, 1, 2, 4, 3, 5, 6, 7, 15])
  assert.deepEqual(frequencies, [5, 5, 5, 1])
  const below = (a, b) => a !== b && (a & b) === a
  const expected = ideals.flatMap(a => ideals.filter(b =>
    below(a, b) && !ideals.some(m => below(a, m) && below(m, b))).map(b => [a, b]))
  assert.equal(covers.length, 13)
  assert.deepEqual(covers, expected)
  const html = renderFigure(duffus.id)
  assert.equal(html.match(/data-ideal="/g).length, ideals.length)
  assert.equal(html.match(/data-edge="/g).length, covers.length)
  assert.equal(renderThumbnail(duffus.id).match(/data-pin="/g).length, ideals.length)
})

test('every selectable decimal is strictly on the correct side of the exact threshold', () => {
  // For c = n/d > 0 compare the squares of 3c⁵+c and 4c^(9/2)
  // using integer arithmetic, independently of the plotting formula.
  const gap = (n, d) => (3n * n ** 5n + n * d ** 4n) ** 2n - 16n * n ** 9n * d
  const d = 10n ** 14n, lo = 161591797338235n
  assert.ok(gap(lo, d) < 0n && gap(lo + 1n, d) > 0n)
  assert.ok(threshold > Number(lo) / Number(d) && threshold < Number(lo + 1n) / Number(d))
  const q = Math.sqrt(threshold)
  assert.ok(Math.abs(3 * q ** 8 - 4 * q ** 7 + 1) < 1e-12)
  assert.equal(compare(threshold).percent, 0)
  assert.deepEqual(bases.filter(c => c !== threshold), Array.from({ length: 100 }, (_, i) => (101 + i) / 100))
  for (const [i, c] of bases.entries()) {
    assert.ok(c > (bases[i - 1] ?? 1))
    const { mean, target, percent } = compare(c)
    assert.ok(Math.abs(mean - (3 * c ** 5 + c) / 4) < 1e-12)
    assert.equal(target, c ** 4.5)
    if (c === threshold) continue
    const exact = gap(BigInt(Math.round(100 * c)), 100n)
    assert.equal(Math.sign(percent), exact < 0n ? -1 : 1)
    assert.equal(c < threshold, exact < 0n)
  }
})
