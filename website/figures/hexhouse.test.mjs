import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { coordinate, hexhouse, orbits, unit, vertices, visits } from './hexhouse.mjs'
import { renderFigure, renderThumbnail } from './index.mjs'

test('the two Hexhouse examples start on the Figure 15 table', () => {
  const paper = readFileSync(new URL(`../../papers/${hexhouse.id}/paper.tex`, import.meta.url), 'utf8')
  assert.ok(paper.includes(vertices.map(v => `(${v})`).join(',\\ ')))
  assert.ok(paper.includes('initial fractions $3/4,1/3$ on sides $0,1$'))
  assert.ok(paper.includes('least positive periods are exactly $4,7,12,28$'))
  const short = orbits['4.50'], long = orbits['4.51']
  assert.deepEqual(short.slice(0, 3), [
    { x: 6 * unit * 3 / 4, y: 0, side: 0 },
    { x: 6 * unit, y: 6 * unit / 3, side: 1 },
    { x: 9 * unit / 2, y: 15 * unit / 2, side: 2 },
  ])
  assert.equal(100 * (long[0].x - short[0].x), unit)
  assert.deepEqual(long[1], short[1])
  assert.equal(100 * long[2].x, 451 * unit)
  assert.equal(100 * long[2].y, 749 * unit)
})

test('all 35 steps are regular parallel chords, including both closing steps', () => {
  // Check incidence and orientation independently of the intersection algorithm.
  const at = i => vertices[i % 6].map(n => unit * n)
  const edge = i => at(i + 1).map((n, k) => n - at(i)[k])
  const cross = ([x, y], [u, v]) => x * v - y * u
  const dot = ([x, y], [u, v]) => x * u + y * v
  for (const [start, period] of [['4.50', 7], ['4.51', 28]]) {
    const path = orbits[start]
    assert.equal(path.length, period)
    const seen = new Set()
    for (const [i, a] of path.entries()) {
      const b = path[(i + 1) % period], c = path[(i + 2) % period]
      const e = edge(a.side), f = edge(b.side)
      const [x, y] = at(a.side)
      const relative = [a.x - x, a.y - y]
      assert.ok(Number.isSafeInteger(a.x) && Number.isSafeInteger(a.y))
      assert.equal(cross(e, relative), 0)
      assert.ok(0 < dot(e, relative) && dot(e, relative) < dot(e, e))
      assert.ok(cross(e, f) > 0)
      const chord = [c.x - a.x, c.y - a.y]
      assert.equal(cross(chord, f), 0)
      assert.ok(dot(chord, f) > 0)
      seen.add([a.x, a.y, b.x, b.y].join(','))
    }
    assert.equal(seen.size, period)
  }
  // Revisiting one point does not close an ordered pair.
  assert.deepEqual(orbits['4.50'][2], orbits['4.50'][5])
})

test('the four outer visits surround the one fixed pair in the inset', () => {
  assert.deepEqual(visits.map(v => [v.step, coordinate(v.x), coordinate(v.y)]), [
    [0, '4.51', '2'], [7, '4.50', '151/75'], [14, '4.49', '2'],
    [21, '4.50', '149/75'], [28, '4.51', '2'],
  ])
  const offsets = visits.map(v => [v.x - 9 * unit / 2, v.y - 2 * unit])
  assert.deepEqual(offsets, [[3, 0], [0, 4], [-3, 0], [0, -4], [3, 0]])
  for (const path of Object.values(orbits)) {
    assert.equal(path.map(p => p.side).join(''), '0124025'.repeat(path.length / 7))
  }
})

test('the reader, plate and exact comparison render without JavaScript', () => {
  const html = renderFigure(hexhouse.id)
  assert.equal(html.match(/data-hx-point=/g).length, 3)
  assert.ok(html.includes('4.50, 7.50'))
  assert.ok(html.includes('AI-reviewed preprint'))
  assert.ok(html.includes('no proof-assistant verification or human peer review'))
  assert.match(html, /<details[\s\S]*151\/75[\s\S]*149\/75[\s\S]*<\/details>/)
  assert.ok(renderThumbnail(hexhouse.id).includes('viewBox="0 0 600 400"'))
})
