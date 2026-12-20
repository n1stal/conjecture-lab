import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { parseFragment } from 'parse5'
import { figureIds, figureTitles, renderFigure, renderThumbnail } from './index.mjs'
import {
  bellScore, bellTests, chebyshev, coinChange, coinId, coinLimit, coinPrefixes,
  factorsOf3, flood, petalPoint, scaledArea, unionClosure,
} from './models.mjs'
import { plot } from './graphics.mjs'

test('all diagrams render before JavaScript, with valid HTML and no unresolved geometry', () => {
  const markup = figureIds.map(id => {
    const figure = renderFigure(id), thumb = renderThumbnail(id)
    assert.ok(figure.includes(figureTitles[id]))
    assert.ok(figure.includes('aria-live="polite"'))
    assert.ok(thumb.includes('viewBox="0 0 600 400"'))
    return figure + thumb
  }).join('')
  const errors = []
  parseFragment(markup, { onParseError: error => errors.push(error.code) })
  assert.deepEqual(errors, [])
  assert.doesNotMatch(markup, /undefined|NaN|Infinity|<script/)
  assert.equal(renderFigure('unknown'), '')
  assert.equal(renderThumbnail('constructor'), '')
})

test('the flooding diagram has the prescribed radius and a silent fourth round', () => {
  for (let k = 3; k <= 8; k++) {
    const { sources, edges, rounds, radius } = flood(k)
    const adj = Array.from({ length: 6 * k }, () => [])
    for (const [a, b] of edges) {
      adj[a].push(b)
      adj[b].push(a)
    }
    const eccentricities = adj.map((_, v) => {
      const distance = adj.map(() => Infinity)
      distance[v] = 0
      const queue = [v]
      for (const i of queue) {
        for (const j of adj[i]) {
          if (distance[j] !== Infinity) continue
          distance[j] = distance[i] + 1
          queue.push(j)
        }
      }
      return Math.max(...distance)
    })
    assert.equal(Math.min(...eccentricities), radius)
    assert.equal(sources.length, k)
    assert.deepEqual(rounds.map(r => r.length), [3 * k, 6 * k, 7 * k - 2, 0])
    assert.equal(3 * k < radius + k - 1, k >= 4)
    for (const [a, b] of rounds[2]) {
      assert.ok(adj[b].every(u => rounds[2].some(([c, d]) => c === u && d === b)))
      assert.ok(adj[a].includes(b))
    }
  }
})

test('the 42 tests match the paper’s signed matrix, local answers and quantum witness', () => {
  const paper = readFileSync(new URL('../../papers/outcome-equality-bell-facet/paper.tex', import.meta.url), 'utf8')
  const matrix = paper.split('W=\\begin{pmatrix}')[1].split('\\end{pmatrix}')[0]
    .trim().split('\\\\').map(row => row.split('&').map(Number))
  const weights = matrix.map(row => row.map(() => 0))
  for (const { i, j, equal, quantum } of bellTests) {
    weights[i][j] = equal ? 1 : -1
    assert.equal(quantum, Number(equal))
  }
  assert.deepEqual(weights, matrix)
  assert.deepEqual(bellScore('local'), { wins: 41, value: 5 })
  assert.deepEqual(bellScore('quantum'), { wins: 42, value: 6 })
})

test('rotated petals have boundary |zⁿ − 1| = t and the reported scaled area', () => {
  for (const n of [2, 8, 48]) {
    for (const t of [0.1, 0.85, 0.95]) {
      // Check the analytical series independently by polygon area.
      let [a, b] = petalPoint(n, t, 0)
      let total = 0
      const samples = 8192
      for (let j = 1; j <= samples; j++) {
        const [x, y] = petalPoint(n, t, 2 * Math.PI * j / samples)
        if (j % 256 === 0) {
          let u = 1, v = 0
          for (let k = 0; k < n; k++) [u, v] = [u * x - v * y, v * x + u * y]
          assert.ok(Math.abs(Math.hypot(u - 1, v) - t) < 1e-12)
        }
        total += a * y - b * x
        a = x
        b = y
      }
      assert.ok(Math.abs(total * n * n / 2 - scaledArea(n, t)) < 1e-5)
      assert.ok(scaledArea(n, t) < -Math.PI * Math.log1p(-t * t))
    }
  }
})

test('Chebyshev curves have the stated product of distances, centroid and extremal tips', () => {
  for (let n = 2; n <= 8; n++) {
    for (const level of [0.5, 1, 2]) {
      const { roots, point, right, bound, gap } = chebyshev(n, level)
      assert.ok(Math.abs(roots.reduce((a, b) => a + b, 0)) < 1e-12)
      assert.equal(Math.sign(bound - right), Math.sign(level - 1))
      assert.ok(Math.abs(point(0, 0)[0] - right) < 1e-12)
      if (level < 1) {
        assert.ok(roots.at(-1) < gap && gap < roots[0])
        assert.ok(roots.reduce((p, root) => p * Math.abs(gap - root), 1) > 1)
      }
      for (let i = 0; i < n; i++) {
        for (let k = 0; k <= 32; k++) {
          const [x, y] = point(i, k / 32)
          const product = roots.reduce((p, root) => p * Math.hypot(x - root, y), 1)
          assert.ok(Math.abs(product - 1) < 1e-12)
        }
      }
    }
  }
})

test('the sieve always removes a member of the highlighted triple', () => {
  const kept = n => factorsOf3(n) % 2 === 0
  for (let x = 1; x <= 27; x++) {
    assert.equal(kept(x), kept(2 * x))
    assert.notEqual(kept(x), kept(3 * x))
  }
  assert.equal(Array.from({ length: 81 }, (_, i) => i + 1).filter(kept).length, 61)
})

test('every one of the 256 possible selections generates exactly its nonempty unions', () => {
  for (let i = 0; i < 256; i++) {
    const bits = Array.from({ length: 8 }, (_, j) => j).filter(j => i & (1 << j))
    const { family, counts } = unionClosure(bits)
    const expected = new Set()
    for (let j = 1; j < 1 << bits.length; j++) {
      expected.add(bits.reduce((s, bit, k) => j & (1 << k) ? s | bit : s, 0))
    }
    assert.deepEqual(family, expected)
    if (i > 1) assert.ok(2 * Math.max(...counts) >= family.size)
  }
})

test('the two illustrated coin systems match the released witnesses and all 19 prefix signs', () => {
  const release = new URL(`../../papers/${coinId}/`, import.meta.url)
  const paper = readFileSync(new URL('paper.tex', release), 'utf8')
  const witnesses = JSON.parse(readFileSync(new URL('minimal.json', release)))
  const values = size => coinPrefixes(size).map(row => row.value)
  const signs = size => coinPrefixes(size).map(row => row.firstFailure ? '-' : '+').join('')
  assert.equal(signs(9), '+++-----+')
  assert.equal(signs(10), '++++--+-++')
  for (const size of [9, 10]) {
    assert.ok(paper.includes(`(${values(size).join(',')})`))
    assert.ok(paper.includes(`\\w{${signs(size)}}`))
    assert.ok(coinLimit >= values(size).at(-1) + values(size).at(-2) - 1)
  }
  assert.deepEqual(values(10), witnesses[signs(10)])
  assert.deepEqual(coinPrefixes(9).map(r => r.firstFailure), [null, null, null, 8, 10, 11, 13, 16, null])
  assert.deepEqual(coinPrefixes(10).map(r => r.firstFailure), [null, null, null, null, 12, 18, null, 36, null, null])
})

test('each displayed payment has the right value and the optimum agrees with breadth-first search', () => {
  for (const system of [9, 10]) {
    const values = []
    for (const row of coinPrefixes(system)) {
      values.unshift(row.value)
      // An edge adds one coin. Distance from zero gives the fewest pieces
      // without using the denomination-by-denomination recurrence in the UI.
      const costs = [0]
      const queue = [0]
      for (const t of queue) {
        for (const v of values) {
          if (t + v > coinLimit || costs[t + v] !== undefined) continue
          costs[t + v] = costs[t] + 1
          queue.push(t + v)
        }
      }
      let firstFailure = null
      for (let amount = 0; amount <= coinLimit; amount++) {
        const state = { system, prefix: values.length, amount }
        const { greedy, optimal } = coinChange(state)
        let remaining = amount
        for (const coin of greedy) {
          assert.equal(coin, values.find(v => v <= remaining))
          remaining -= coin
        }
        assert.equal(remaining, 0)
        assert.ok(optimal.every(v => values.includes(v)))
        assert.equal(optimal.reduce((a, b) => a + b, 0), amount)
        assert.equal(optimal.length, costs[amount])
        if (greedy.length > optimal.length) firstFailure ??= amount
        if (amount > 0) {
          const svg = plot(coinId, state)
          assert.doesNotMatch(svg, /undefined|NaN|Infinity/)
          assert.ok(Math.max(new Set(greedy).size, new Set(optimal).size) <= 4)
        }
      }
      assert.equal(firstFailure, row.firstFailure)
    }
  }
})

test('the guided example repairs 8 without claiming the new prefix is orderly', () => {
  const change = (prefix, amount) => coinChange({ system: 9, prefix, amount })
  assert.deepEqual(change(4, 8), { greedy: [5, 2, 1], optimal: [4, 4], firstFailure: 8 })
  assert.deepEqual(change(5, 8), { greedy: [7, 1], optimal: [4, 4], firstFailure: 10 })
  assert.deepEqual(change(5, 10), { greedy: [7, 2, 1], optimal: [5, 5], firstFailure: 10 })
  assert.deepEqual(change(9, 16), { greedy: [16], optimal: [16], firstFailure: null })
})
