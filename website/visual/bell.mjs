// Objects from sections 2–4 of the published paper. A question number is a
// position in one player's list. A vertex number instead names a ray.
import { alice, bob, rays, aliceRays, bobRays, bellTests } from '../figures/models.mjs'
import words from './words.json' with { type: 'json' }

export const questions = [aliceRays, bobRays]
export const directions = rays
export const rules = bellTests.map((test, index) => ({
  ...test,
  index,
  left: aliceRays[test.i],
  right: bobRays[test.j],
}))
export const joins = rules.filter(rule => rule.equal)
export const edges = rules.filter(rule => !rule.equal)
export const edgeAt = v => edges.filter(e => e.left === v || e.right === v)
export const neighbors = v =>
  edgeAt(v)
    .map(e => (e.left === v ? e.right : e.left))
    .sort((a, b) => a - b)
export const paperPlan = [...alice, ...bob]
export const evaluation = (plan, rule) => (plan[rule.i] === plan[10 + rule.j]) === rule.equal
export function grade(plan) {
  const misses = rules.filter(rule => !evaluation(plan, rule))
  return { misses, correct: rules.length - misses.length }
}

// The order matches the supplement. Each row concatenates Alice's ten
// answers and Bob's ten answers from one of the 100 tight strategies.
// This is the data for the equality projection, not the 960-row certificate.
export const source =
  'https://github.com/n1stal/conjecture-lab/blob/daf2b180970173e11e36ebd1ae2feb3169833804/PalomarPackages/OutcomeEquality/data.json'
export const certificate = words.map((word, n) => {
  const plan = Array.from(word, Number)
  const { misses } = grade(plan)
  if (misses.length !== 1) throw Error('Certificate row ' + (n + 1) + ' is not tight')
  const equalities = Array.from({ length: 100 }, (_, k) =>
    Number(plan[Math.floor(k / 10)] === plan[10 + (k % 10)])
  )
  return { row: n + 1, plan, miss: misses[0].index, equalities }
})
export const group = index => certificate.filter(plan => plan.miss === index)

// Permute color names without loss of generality. The three axes are a,
// b, c, and the common neighbor 13 takes the fourth color d. A tested
// edge joins 1 to 3, and one joins 5 to 11. There is NO 7–9 edge.
export const axes = { 0: 'a', 2: 'b', 8: 'c', 13: 'd' }
export const diagonals = [4, 6, 10, 12]
export const variants = [
  ['a', 'b'],
  ['a', 'c'],
  ['b', 'b'],
  ['b', 'c'],
]
export function obstruction(index) {
  const [one, eleven] = variants[index]
  const assigned = { ...axes, 1: one, 3: one === 'a' ? 'b' : 'a', 11: eleven, 5: eleven === 'b' ? 'c' : 'b' }
  const constraints = []
  for (const body of diagonals) {
    const triple = neighbors(body).filter(v => v !== 13)
    const remaining = triple.find(v => v === 7 || v === 9)
    const known = triple.filter(v => v !== remaining)
    const available = ['a', 'c'].filter(x => new Set([...known.map(v => assigned[v]), x]).size <= 2)
    if (available.length === 1) constraints.push({ body, triple, known, remaining, forced: available[0] })
  }
  const witness = [7, 9]
    .map(v => constraints.filter(c => c.remaining === v))
    .find(pair => pair.length === 2 && pair[0].forced !== pair[1].forced)
  if (!witness) throw Error('Expected contradictory constraints')
  return { assigned, witness, conflict: witness[0].remaining }
}

const dot = (p, q) => p.reduce((sum, x, i) => sum + x * q[i], 0)
export function basis([a, b, c, d]) {
  return [
    [a, b, c, d],
    [-b, a, d, -c],
    [-c, -d, a, b],
    [-d, c, -b, a],
  ]
}

// Rows and columns are outcomes, not inputs. Integers suffice throughout:
// the denominators are 4, 8, 12, 16, 24 or 36, all divisors of 144.
export const denominator = 144
export function quantum(i, j) {
  const u = rays[aliceRays[i]],
    v = rays[bobRays[j]]
  const scale = denominator / (4 * dot(u, u) * dot(v, v))
  const a = basis(u),
    b = basis(v)
  const cells = a.map(p => b.map(q => scale * dot(p, q) ** 2))
  const diagonal = cells.reduce((sum, row, s) => sum + row[s], 0)
  return { cells, diagonal, probability: diagonal / denominator }
}
export function fraction(x, d = denominator) {
  if (!Number.isInteger(x) || !Number.isInteger(d) || x < 0 || x > d || d <= 0)
    throw RangeError('Probability outside the table')
  if (x === 0 || x === d) return String(x / d)
  let a = x,
    b = d
  while (b) [a, b] = [b, a % b]
  return x / a + '/' + d / a
}
export const quantumWins = rules.filter(r => quantum(r.i, r.j).probability === Number(r.equal)).length
