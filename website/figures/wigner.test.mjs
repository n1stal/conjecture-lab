import { test } from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { centers, packet, slices, terms, wigner } from './wigner.mjs'

const paper = readFileSync(new URL(`../../papers/${wigner.id}/paper.tex`, import.meta.url), 'utf8')
const matrix = [[1, 1, 1], [1, 1, -1], [1, -1, 1]]
const vector = [-1, 1, 1]
test('packet and midpoint strips, normalized measurement and right-hand signs match the paper', () => {
  assert.ok(paper.includes(centers.map((x, i) => `q_${i}=${x}`).join(',\\quad ')))
  assert.ok(paper.includes('S=\\begin{pmatrix}' + matrix.map(row => row.join('&')).join('\\\\') + '\\end{pmatrix}'))
  assert.ok(paper.includes(`v=(${vector.join(',')})^T`))
  const coordinates = [...centers, ...slices().map(row => row.position)].sort((a, b) => a - b)
  assert.deepEqual(coordinates, [0, 5, 10, 15, 20, 30])
  assert.ok(coordinates.slice(1).every((x, i) => x - coordinates[i] > 2))
  assert.equal(packet(-.9), 0)
  assert.equal(packet(.9), 0)
  const norm = vector.reduce((s, v) => s + v * v, 0)
  for (const sign of [1, -1]) {
    const total = vector.reduce((s, v, i) => s + vector.reduce((r, u, j) =>
      r + v * (sign === 1 ? 1 : matrix[i][j]) * u, 0), 0)
    assert.deepEqual(terms(sign), [3, -2, -2, sign * 2])
    assert.equal(terms(sign).reduce((s, n) => s + n, 0), total)
    assert.equal(total / (3 * norm), sign === 1 ? 1 / 9 : -1 / 3)
  }
})

test('all displayed samples agree with direct numerical integration of the original Wigner kernel', () => {
  // Independent uniform grid on the full support, using both orientations.
  // Normalization is computed on t rather than using the midpoint formula.
  const h = 1 / 128
  const bump = t => Math.abs(t) < .9 ? Math.exp(1 - 1 / (1 - (t / .9) ** 2)) : 0
  let mass = 0
  for (let t = -1; t <= 1; t += h) mass += h * bump(t) ** 2
  for (const { position: x, points } of slices()) {
    const fibers = []
    for (let y = -32; y <= 32; y += h) {
      const f = centers.map(q => bump(x + y / 2 - q))
      const g = centers.map(q => bump(x - y / 2 - q))
      for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
        const product = f[i] * g[j]
        if (product) fibers.push([y, product * h / (6 * Math.PI * mass), matrix[i][j]])
      }
    }
    for (const { p, value } of points) {
      let original = 0, reverse = 0
      for (const [y, weight, sign] of fibers) {
        const real = weight * Math.cos(p * y)
        original += real
        reverse += real * sign
      }
      assert.ok(Math.abs(value - original) < 1e-12)
      assert.ok(Math.abs((x === 20 ? -value : value) - reverse) < 1e-12)
      assert.equal(original ** 2, reverse ** 2)
    }
  }
})
