// The diagrams use the constructions in papers/<id>/paper.tex. All the
// numerical plots illustrate examples. Verification belongs to the source records.

export const floodingId = 'amnesiac-flooding'
export const bellId = 'outcome-equality-bell-facet'
export const areaId = 'klr-subunit-area-exact-leading'
export const centroidId = 'erdos-nonseparable-centroid-radius-1976'
export const triplesId = 'erdos-graham-1979-infinite-triplefree-density'
export const franklId = 'frankl-bound-385'
export const coinId = 'vancott-zhang-nine-ten'

export function flood(k) {
  // Each block is a path a–b–c–d–e with h joined to b, c and d. Only
  // consecutive blocks are joined. In particular there is no wraparound.
  const neighbors = Array.from({ length: 6 * k }, () => [])
  const edges = []
  function join(a, b) {
    neighbors[a].push(b)
    neighbors[b].push(a)
    edges.push([a, b])
  }
  const sources = []
  for (let i = 0; i < 6 * k; i += 6) {
    if (i) join(i - 2, i)
    for (let j = 0; j < 4; j++) join(i + j, i + j + 1)
    for (let j = 1; j <= 3; j++) join(i + 5, i + j)
    sources.push(i + 2)
  }

  // Simulate the synchronous recurrence, including the first silent round.
  const rounds = [sources.flatMap(a => neighbors[a].map(b => [a, b]))]
  while (rounds.at(-1).length) {
    const heard = neighbors.map(() => new Set())
    for (const [a, b] of rounds.at(-1)) heard[b].add(a)
    const next = []
    heard.forEach((senders, a) => {
      if (senders.size) {
        for (const b of neighbors[a]) {
          if (!senders.has(b)) next.push([a, b])
        }
      }
    })
    rounds.push(next)
  }
  return { sources, edges, rounds, radius: Math.floor(5 * k / 2) }
}

// Equation (1) of the Bell paper, in its original row and column order.
// '+' rewards equality, '-' penalizes equality, '.' ignores the input pair.
const tests = [
  '.+.--...-.',
  '-.+......-',
  '...+..-..-',
  '-.....----',
  '...-.-.-.-',
  '..-..+..--',
  '----.....-',
  '..-.-.-..-',
  '-...-..+.-',
  '--..-.-.-+',
]
export const alice = [0, 1, 1, 2, 2, 3, 2, 2, 1, 0]
export const bob = [3, 1, 1, 1, 3, 3, 3, 1, 1, 0]
export const rays = [
  [0, 0, 1, 0], [0, 1, -1, 0], [0, 1, 0, 0], [0, 1, 1, 0],
  [1, -1, -1, 0], [1, -1, 0, 0], [1, -1, 1, 0], [1, 0, -1, 0],
  [1, 0, 0, 0], [1, 0, 1, 0], [1, 1, -1, 0], [1, 1, 0, 0],
  [1, 1, 1, 0], [0, 0, 0, 1],
]
export const aliceRays = [1, 2, 3, 5, 6, 7, 8, 9, 11, 13]
export const bobRays = [0, 1, 2, 3, 4, 7, 10, 11, 12, 13]
const dot = (a, b) => a.reduce((sum, v, i) => sum + v * b[i], 0)

// The probability of equal labels in the paper’s two-ququart strategy is
// the squared cosine between the input rays. It is exactly 0 or 1 on each
// of these 42 tests. The model computes the witness, not the facet proof.
export const bellTests = tests.flatMap((row, i) => [...row].flatMap((rule, j) => {
  if (rule === '.') return []
  const a = rays[aliceRays[i]]
  const b = rays[bobRays[j]]
  return [{
    i, j, equal: rule === '+',
    alice: alice[i], bob: bob[j],
    local: Number(alice[i] === bob[j]),
    quantum: dot(a, b) ** 2 / (dot(a, a) * dot(b, b)),
  }]
}))

export function bellScore(strategy) {
  return bellTests.reduce((score, test) => {
    const p = test[strategy]
    score.wins += test.equal ? p : 1 - p
    score.value += test.equal ? p : -p
    return score
  }, { wins: 0, value: 0 })
}

// One boundary component of |zⁿ − 1| < t, with all others obtained by
// rotation. Reparameterize near π to sample the tip well even at large t.
export function petalPoint(n, t, u) {
  const theta = u + t * Math.sin(u)
  const a = 1 + t * Math.cos(theta)
  const b = t * Math.sin(theta)
  const r = Math.hypot(a, b) ** (1 / n)
  const angle = Math.atan2(b, a) / n
  return [r * Math.cos(angle), r * Math.sin(angle)]
}

export function scaledArea(n, t) {
  // The paper's example has n × area = ∫_{|w|<t} |1+w|^(2/n−2) dA.
  // Expand (1+w)^(1/n−1) in powers of w. Angular integration eliminates
  // cross terms, leaving π t² Σ (binomial(1/n−1,m) t^m)² / (m+1).
  // Successive nonnegative terms shrink by at least the factor t².
  let coefficient = 1
  let sum = 1
  for (let m = 1; m < 4096; m++) {
    coefficient *= t * (1 - 1 / (n * m))
    const term = coefficient ** 2 / (m + 1)
    sum += term
    if (term < 1e-14 * (1 - t ** 2)) break
  }
  return Math.PI * t ** 2 * sum
}

export function chebyshev(n, level) {
  // The monic polynomial is T_n(z / scale) / level. For z = scale
  // cos(θ−iu), the level equation becomes cos²(nθ) + sinh²(nu) = level².
  const bound = 2 ** (1 - 1 / n)
  const scale = bound * level ** (-1 / n)
  const roots = Array.from({ length: n }, (_, j) =>
    scale * Math.cos((2 * j + 1) * Math.PI / (2 * n)))
  const right = level <= 1
    ? scale * Math.cos(Math.acos(level) / n)
    : scale * Math.cosh(Math.acosh(level) / n)
  const arc = Math.acos(Math.min(1, level))
  function point(j, v) {
    const t = j * Math.PI + arc + v * (Math.PI - 2 * arc)
    const u = Math.asinh(Math.sqrt(Math.max(0, level ** 2 - Math.cos(t) ** 2))) / n
    return [
      scale * Math.cos(t / n) * Math.cosh(u),
      scale * Math.sin(t / n) * Math.sinh(u),
    ]
  }
  // At this interior critical point the modulus is 1 / level. Moving
  // vertically can only increase every distance to a real root.
  const gap = level < 1 ? scale * Math.cos(Math.floor(n / 2) * Math.PI / n) : null
  return { bound, right, roots, point, gap }
}

export function factorsOf3(x) {
  let count = 0
  while (x > 0 && x % 3 === 0) {
    count++
    x /= 3
  }
  return count
}

export const setNames = ['∅', '{a}', '{b}', '{a,b}', '{c}', '{a,c}', '{b,c}', '{a,b,c}']
export const setOrder = [0, 1, 2, 4, 3, 5, 6, 7]

export function unionClosure(selected) {
  // Sets are three-bit masks. After processing each generator, the
  // family consists of all unions of one or more generators so far.
  const family = new Set()
  for (const s of selected) {
    for (const t of [...family]) family.add(s | t)
    family.add(s)
  }
  const counts = [1, 2, 4].map(bit => [...family].filter(s => s & bit).length)
  return { family, counts }
}

// The second nine-value example in §1 and the ten-value witness that
// requires 47 in §3. These lists illustrate the proof, not the exclusions.
const witnesses = {
  9: [1, 2, 4, 5, 7, 8, 10, 13, 16],
  10: [1, 2, 4, 6, 9, 11, 18, 23, 35, 47],
}
export const coinLimit = 100
const prefixTables = new Map()

export function coinPrefixes(system) {
  if (prefixTables.has(system)) return prefixTables.get(system)

  // Store an actual payment for each amount. With a new coin v, greedy
  // must take it whenever it fits. The optimum can instead omit it. Work
  // upwards so the remainder can already use any number of copies of v.
  const greedy = Array.from({ length: coinLimit + 1 }, (_, t) => Array(t).fill(1))
  const optimal = greedy.slice()
  const rows = witnesses[system].map(value => {
    if (value > 1) {
      for (let t = value; t <= coinLimit; t++) {
        greedy[t] = [value, ...greedy[t - value]]
        if (1 + optimal[t - value].length < optimal[t].length) {
          optimal[t] = [value, ...optimal[t - value]]
        }
      }
    }
    // One and two values are always orderly. For every other prefix here
    // the Kozen–Zaks bound on the first failure is at most 47 + 35 < 100.
    const first = greedy.findIndex((g, t) => g.length > optimal[t].length)
    return { value, greedy: greedy.slice(), optimal: optimal.slice(), firstFailure: first < 0 ? null : first }
  })
  prefixTables.set(system, rows)
  return rows
}

export function coinChange({ system, prefix, amount }) {
  const row = coinPrefixes(system)[prefix - 1]
  return { greedy: row.greedy[amount], optimal: row.optimal[amount], firstFailure: row.firstFailure }
}
