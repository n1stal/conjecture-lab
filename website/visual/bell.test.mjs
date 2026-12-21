import test from 'node:test'
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import {
  axes,
  certificate,
  grade,
  group,
  paperPlan,
  questions,
  directions,
  denominator,
  quantum,
  basis,
  obstruction,
  edges,
  joins,
  rules,
  quantumWins,
  variants,
  fraction,
  neighbors,
} from './bell.mjs'
import words from './words.json' with { type: 'json' }

// The signed matrix in Eq. (1) is printed in row-major order.
test('the 42 rules occupy precisely the signed positions in the paper', () => {
  const text = readFileSync(
    new URL('../../papers/outcome-equality-bell-facet/paper.tex', import.meta.url),
    'utf8'
  )
  const rows = text
    .split('\\begin{pmatrix}')[1]
    .split('\\end{pmatrix}')[0]
    .trim()
    .split('\n')
    .map(line => line.replace(/\\+$/, '').split('&').map(Number))
  assert.equal(rows.length, 10)
  const signed = rows.flatMap((row, i) => row.flatMap((s, j) => (s ? [[i, j, s === 1]] : [])))
  assert.deepEqual(
    rules.map(({ i, j, equal }) => [i, j, equal]),
    signed
  )
  assert.equal(edges.length, 36)
  assert.equal(joins.length, 6)
  assert.deepEqual(
    joins.map(x => x.left),
    [1, 2, 3, 7, 11, 13]
  )
  assert(joins.every(x => x.left === x.right))
  assert.equal(grade(paperPlan).correct, 41)
  assert.deepEqual(grade(paperPlan).misses, [rules[0]])
  assert.deepEqual(paperPlan, certificate[12].plan)
  const change = paperPlan.slice()
  change[11] = 0
  assert.deepEqual(
    grade(change).misses.map(t => [t.i, t.j]),
    [[9, 1]]
  )
})

test('the 100 tight plans, the ordered rays and all tested pairs are the pinned supplement', () => {
  const sha = 'daf2b180970173e11e36ebd1ae2feb3169833804'
  const name = 'PalomarPackages/OutcomeEquality/data.json'
  const blob = execFileSync('git', ['show', sha + ':' + name])
  assert.equal(
    createHash('sha256').update(blob).digest('hex'),
    '041487fdd0ff462e7b95425acd2643d61a16626b6206206b5cd2c22d1f6face7'
  )
  const data = JSON.parse(blob)
  assert.deepEqual(
    words,
    data.worlds.map(w => w.flat().join(''))
  )
  assert.deepEqual(data.vec, directions)
  assert.deepEqual([data.A, data.B], questions)
  assert.deepEqual(edges.map(e => [e.left, e.right]).sort(), data.ori.sort())
  assert.deepEqual(
    joins.map(e => e.left),
    data.S
  )
  assert.equal(certificate.length, 100)
})

test('the four rows obstruct all 16 remaining assignments independently of the table', () => {
  const expected = [
    [9, 4, 'a', 10, 'c'],
    [7, 6, 'c', 12, 'a'],
    [7, 6, 'a', 12, 'c'],
    [9, 4, 'c', 10, 'a'],
  ]
  assert.deepEqual(
    neighbors(13),
    Array.from({ length: 13 }, (_, i) => i)
  )
  assert(!neighbors(7).includes(9))
  assert.deepEqual(
    [neighbors(1), neighbors(3), neighbors(5), neighbors(11)].map(r => r.filter(v => [0, 2, 8].includes(v))),
    [[8], [8], [0], [0]]
  )
  assert([7, 9].every(v => neighbors(v).includes(2)))
  assert(neighbors(1).includes(3) && neighbors(11).includes(5))
  assert(neighbors(0).includes(2) && neighbors(2).includes(8) && neighbors(8).includes(0))
  assert.deepEqual(axes, { 0: 'a', 2: 'b', 8: 'c', 13: 'd' })
  for (let i = 0; i < 4; i++) {
    const {
      witness: [u, v],
      assigned,
      conflict,
    } = obstruction(i)
    assert.deepEqual([conflict, u.body, u.forced, v.body, v.forced], expected[i])
    assert.deepEqual(variants[i], [assigned[1], assigned[11]])
    for (const x of ['a', 'c'])
      for (const y of ['a', 'c']) {
        const colors = { ...assigned, 7: x, 9: y }
        const blocked = [4, 6, 10, 12].filter(d => new Set(neighbors(d).map(n => colors[n])).size === 4)
        assert(blocked.length > 0)
        for (const row of [u, v]) {
          assert.equal(blocked.includes(row.body), colors[conflict] !== row.forced)
        }
      }
  }
})

test('the 4 × 4 Born tables have uniform marginals on every possible input pair', () => {
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0)
  for (const vector of directions) {
    const R = basis(vector)
    for (let i = 0; i < 4; i++)
      for (let j = 0; j < 4; j++) assert.equal(dot(R[i], R[j]), i === j ? dot(vector, vector) : 0)
  }
  for (const [i, left] of questions[0].entries())
    for (const [j, right] of questions[1].entries()) {
      const u = directions[left],
        v = directions[right]
      const { cells, probability } = quantum(i, j)
      assert.equal(probability, dot(u, v) ** 2 / (dot(u, u) * dot(v, v)))
      assert(cells.flat().every(p => Number.isInteger(p) && p >= 0 && p <= 36))
      for (let k = 0; k < 4; k++) {
        assert.equal(
          cells[k].reduce((a, b) => a + b),
          denominator / 4
        )
        assert.equal(
          cells.reduce((a, b) => a + b[k], 0),
          denominator / 4
        )
      }
    }
  for (const { i, j, equal } of rules) assert.equal(quantum(i, j).probability, Number(equal))
  assert.equal(quantumWins, 42)
  assert.deepEqual(
    quantum(0, 4).cells[0].map(x => fraction(x)),
    ['0', '1/24', '1/24', '1/6']
  )
  assert.deepEqual(quantum(0, 3).cells[0], [0, 0, 0, 36])
})

// Row elimination on the small integers from section 4. A nonzero
// determinant modulo 1009 is nonzero as an integer.
function rank(rows) {
  const r = rows.map(row => [...row])
  let pivot = 0
  for (let j = 0; j < r[0].length && pivot < r.length; j++) {
    const i = r.findIndex((row, k) => k >= pivot && row[j] !== 0)
    if (i < 0) continue
    ;[r[pivot], r[i]] = [r[i], r[pivot]]
    for (let k = pivot + 1; k < r.length; k++) {
      const n = r[k][j]
      if (n === 0) continue
      for (let c = j; c < r[k].length; c++) r[k][c] = (r[k][c] * r[pivot][j] - n * r[pivot][c]) % 1009
    }
    pivot++
  }
  return pivot
}

test('the certificate accounts for 41 scored and 58 unscored independent differences', () => {
  const positions = rules.map(r => 10 * r.i + r.j)
  const free = Array.from({ length: 100 }, (_, k) => k).filter(k => !positions.includes(k))
  assert.equal(free.length, 58)
  const firsts = [],
    changes = []
  for (const { index } of rules) {
    const [rep, ...rest] = group(index)
    firsts.push(rep.equalities)
    for (const next of rest) {
      const difference = next.equalities.map((x, k) => x - rep.equalities[k])
      assert(positions.every(k => difference[k] === 0))
      changes.push(free.map(k => difference[k]))
    }
  }
  assert.equal(rank(firsts.map(eq => [1, ...positions.map(k => eq[k])])), 42)
  assert.equal(rank(changes), 58)
  assert.equal(rank(certificate.map(plan => [1, ...plan.equalities])), 100)
  const original = certificate[12].equalities
  const swap = paperPlan.slice()
  swap[0] = 2
  assert.deepEqual(grade(swap).misses, [rules[0]])
  const changed = original.flatMap((x, k) =>
    Number(swap[Math.floor(k / 10)] === swap[10 + (k % 10)]) === x ? [] : [k]
  )
  assert.deepEqual(changed, [9])
  assert(free.includes(9))
})
