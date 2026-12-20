import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { ecclesId, family, incidence } from './eccles.mjs'
import { renderFigure } from './index.mjs'

// Independently enumerate all masks on the ground set, including the empty set.
const mask = s => [...s].reduce((n, i) => n | (1 << (i - 1)), 0)
const bits = n => n.toString(2).replaceAll('0', '').length
function count(sets, dimensions) {
  const elements = Array.from({ length: dimensions }, (_, j) => 1 << j)
  const roots = sets.map(s => elements.filter(i => {
    if (!(i & s)) return false
    for (let t = 0; t < 1 << dimensions; t++) {
      if ((t & i) && (t & s) === t && !sets.includes(t)) return false
    }
    return true
  }))
  assert.ok(roots.every(row => row.length > 0))
  const counts = elements.map(i => roots.filter(row => row.includes(i)).length)
  const weight = sets.reduce((n, s) => n + bits(s), 0)
  const ones = sets.reduce((n, _, index) => n + bits(index), 0)
  return { counts, weight, ones, gap: weight - ones - Math.max(...counts) }
}

test('the seven members and every root agree with the manuscript and the literal subset test', () => {
  const paper = readFileSync(new URL(`../../papers/${ecclesId}/paper.tex`, import.meta.url), 'utf8')
  const row = label => paper.split(label + '&')[1].split('\\\\')[0].split('&')
  assert.deepEqual(family, row('member'))
  const roots = family.map(s => incidence.filter(e => e.roots.includes(s)).map(e => e.i).join(','))
  assert.deepEqual(roots, row('roots'))
  assert.deepEqual(incidence.map(e => e.members.length), [5, 5, 2, 2])
  assert.deepEqual(incidence.map(e => [...e.missing].sort()), [['14'], ['23'], ['23', '3'], ['14', '4']])
  assert.deepEqual(count(family.map(mask), 4), { counts: [4, 4, 0, 0], weight: 14, ones: 9, gap: 1 })
})

test('the doubled family adds no new root and the gap grows from one to two', () => {
  const sets = family.map(mask)
  const doubled = count([...sets, ...sets.map(n => n | 16)], 5)
  assert.deepEqual(doubled, { counts: [8, 8, 0, 0, 0], weight: 35, ones: 25, gap: 2 })
  const html = renderFigure(ecclesId)
  assert.match(html, /14 &gt; 9 \+ 4 = 13/)
  assert.match(html, /25 \+ 8 = 33/)
  assert.equal(html.match(/<b>1<\/b>/g).length, 9)
})
