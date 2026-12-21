// Static, print and interactive diagrams use the same coordinates.
import {
  rules,
  joins,
  edges,
  questions,
  paperPlan,
  grade,
  evaluation,
  quantum,
  fraction,
  group,
  obstruction,
  axes,
  quantumWins,
} from './bell.mjs'
import { escape as esc } from '../lib/html.mjs'

const ink = '#1d1c19',
  blue = '#294b87',
  copper = '#9d411f',
  paper = '#f9f8f3'
const gold = '#885a12',
  soft = '#827f76',
  green = '#266557'
const pigments = [blue, copper, green, gold]
const colors = { a: blue, b: copper, c: green, d: gold }
const gray = '#5e5e56',
  faint = '#cbc9bd'
const each = (list, fn) => list.map(fn).join('')
const times = (n, fn) => Array.from({ length: n }, (_, i) => fn(i)).join('')
const angle = (i, n) => (i * 2 * Math.PI) / n
const point = (x, y, r, a) => [+(x + r * Math.sin(a)).toFixed(2), +(y - r * Math.cos(a)).toFixed(2)]
const segment = (a, b) => 'M' + a.join(' ') + 'L' + b.join(' ')
const span = (a, b, color, width = 1, attr = '') =>
  `<path d="${segment(a, b)}" stroke="${color}" stroke-width="${width}" ${attr}/>`
const text = (x, y, value, size = 24, color = ink, face = 'mono', anchor = 'middle') =>
  `<text x="${x}" y="${y}" fill="${color}" class="p-${face}" font-size="${size}" text-anchor="${anchor}">${esc(value)}</text>`
const circ = ([x, y], r, fill = paper, line = 'none', weight = 1) =>
  `<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}" stroke="${line}" stroke-width="${weight}"/>`
const pin = (p, value, fill = blue, solid = true, radius = 21, font = 22) => {
  const [x, y] = p
  return (
    circ(p, radius + 2, paper) +
    circ(p, radius, solid ? fill : paper, fill, 1.8) +
    text(x, y + 0.34 * font, value, font, solid ? paper : fill)
  )
}

function scale(x, y, r, n = 96) {
  const ticks = times(n, i =>
    segment(point(x, y, r, angle(i, n)), point(x, y, r + (i % 4 ? 5 : 12), angle(i, n)))
  )
  return `<g stroke="${soft}" opacity=".72"><circle cx="${x}" cy="${y}" r="${r - 4}" fill="none"/><path d="${ticks}"/></g>`
}
const field = ([x, y]) => span([x - 9, y], [x + 9, y], faint) + span([x, y - 9], [x, y + 9], faint)
const corners = [
  [16, 16],
  [584, 16],
  [16, 524],
  [584, 524],
]
function frame(label, content) {
  return `<svg class="argument-plate" viewBox="0 0 600 540" role="img" aria-label="${esc(label)}" focusable="false">
    ${each(corners, p => field(p))}${content}</svg>`
}

const line = (side, i) => [48 + 56 * i, side === 0 ? 119 : 421]
const pair = q => '(' + q.i + ', ' + q.j + ')'
const demand = r => (r.equal ? 'the same answer' : 'different answers')
const matchInk = r => (r.equal ? copper : blue)
const wire = (q, hi = false, fail = false) => {
  const a = line(0, q.i),
    b = line(1, q.j)
  const k = fail ? '#9b2516' : matchInk(q)
  if (hi) return span(a, b, paper, 11) + span(a, b, k, 5, 'class="ink-stroke" pathLength="1"')
  return span(a, b, k, q.equal ? 3 : 1.55, `opacity="${q.equal ? 0.48 : 0.245}"`)
}

function game(mode, state) {
  const test = rules[state.test],
    showPlan = mode === 'plan',
    showLinks = mode === 'join'
  const plan = state.plan
  const { misses, correct } = grade(plan)
  const high = showPlan ? misses : showLinks ? joins : [test]
  const label = showPlan
    ? `This plan passes ${correct} of 42 tests. ${misses.length === 1 ? 'One miss at' : misses.length + ' misses, starting with'} ${pair(misses[0])}.`
    : showLinks
      ? 'The six matching pairs are connected in copper. Each pair will become a single vertex.'
      : `Alice gets ${test.i}, Bob gets ${test.j}. They need ${demand(test)}.`
  const circles = times(2, side => {
    const title = side ? 'Bob' : 'Alice'
    const y = side === 0 ? 119 : 421
    return (
      text(301, side === 0 ? 46 : 512, title, 34, ink, 'serif') +
      times(10, i => {
        const a = line(side, i),
          p = plan[i + 10 * side]
        const focused = high.some(q => i === (side ? q.j : q.i))
        const face = showPlan ? pigments[p] : showLinks ? (focused ? copper : blue) : matchInk(test)
        const mark = showPlan ? p : showLinks ? questions[side][i] : i
        return `<g${showPlan ? ` data-input="${side * 10 + i}"` : ''}>
        ${showPlan || showLinks ? text(a[0], y + (side ? 52 : -36), i, 20, gray) : ''}
        ${showPlan && focused ? circ(a, 26, paper, '#9b2516', 2.45) : ''}
        ${pin(a, mark, face, showPlan || focused, 20, 22)}
      </g>`
      })
    )
  })
  const wires =
    each(
      rules.filter(q => !high.includes(q)),
      q => wire(q)
    ) + each(high, q => wire(q, true, showPlan))
  return frame(label, wires + circles)
}

const center = [300, 270]
const sequence = [0, 5, 11, 4, 8, 1, 3, 6, 2, 7, 9, 10, 12]
const place = sequence.reduce((map, v, i) => ({ ...map, [v]: point(...center, 220, angle(i, 13)) }), {
  13: center,
})
const netEdge = (edge, active, color) =>
  span(
    place[edge.left],
    place[edge.right],
    active ? color : '#a7a89c',
    active ? 2.8 : 1.35,
    active ? '' : 'opacity=".48"'
  )

function graph(stage) {
  const emphasize = ({ left, right }) =>
    stage === 0
      ? left === 13 || right === 13
      : stage === 1
        ? [left, right].every(v => v in axes && v !== 13)
        : [left, right].every(v => v in axes || [1, 3, 5, 11, 7, 9].includes(v)) &&
          ![left, right].some(v => v === 13)
  const label = [
    'Vertex 13 sits at the center and touches every other vertex. It uses color d.',
    'Vertices 0, 2 and 8 form a triangle. They use the three remaining colors a, b and c.',
    'Vertices 1 and 3 swap a and b. Vertices 5 and 11 swap b and c. Each of 7 and 9 may use a or c.',
  ][stage]
  const hue = stage === 0 ? gold : blue
  const links =
    each(
      edges.filter(e => !emphasize(e)),
      e => netEdge(e, false)
    ) + each(edges.filter(emphasize), e => netEdge(e, true, hue))
  const pins = times(14, v => {
    const active = v === 13 || (stage >= 1 && v in axes)
    if (active) return pin(place[v], v, colors[axes[v]], true, 23, 23)
    const unused = stage === 2 && [4, 6, 10, 12].includes(v)
    return pin(place[v], v, unused ? gray : blue, false)
  })
  return frame(label, scale(...center, 244, 104) + links + pins)
}

// Each body diagonal still needs a color. Its three neighbors must leave
// at least one unused after reserving d for the apex.
function deadEnd(index) {
  const { assigned, witness, conflict } = obstruction(index)
  const question = `Vertex ${conflict} would have to be both ${witness[0].forced} and ${witness[1].forced}.`
  const parts = each(witness, ({ body, known, forced }, j) => {
    const x = 153 + 294 * j
    const a = [x - 55, 108],
      b = [x + 55, 108],
      target = [x, 240],
      c = [x, 384]
    return (
      text(x, 50, 'Neighbors of ' + body, 23, gray, 'sans') +
      [a, b, c].map(p => span(target, p, blue, 2.4)).join('') +
      pin(target, body, ink, false, 28, 26) +
      pin(a, known[0], colors[assigned[known[0]]], true, 25) +
      pin(b, known[1], colors[assigned[known[1]]], true, 25) +
      pin(c, conflict, colors[forced], true, 30, 27) +
      text(a[0] - 46, a[1] + 9, assigned[known[0]], 30, colors[assigned[known[0]]], 'italic') +
      text(b[0] + 46, b[1] + 9, assigned[known[1]], 30, colors[assigned[known[1]]], 'italic') +
      text(x, 463, `${conflict} needs ${forced}`, 34, colors[forced], 'serif')
    )
  })
  return frame(
    question,
    parts +
      span([300, 65], [300, 473], faint) +
      text(300, 514, 'Color d is already taken by 13', 22, gray, 'sans')
  )
}

// Equal outcomes concentrate on the diagonal. The common denominator
// allows the inked area in each square to be proportional to probability.
function joint(index) {
  const r = rules[index]
  const { cells, probability } = quantum(r.i, r.j)
  const size = 94,
    x = 140,
    y = 109
  const label = `Questions ${pair(r)}. Match probability ${probability}. Rows are Alice’s colors, columns Bob’s. ${cells.map(row => row.map(n => fraction(n)).join(', ')).join('. ')}. Every row and column sums to one quarter.`
  const heading =
    text(328, 34, `Bob · Question ${r.j}`, 24, ink, 'sans') +
    `<g transform="translate(36 297) rotate(-90)">${text(0, 0, `Alice · Question ${r.i}`, 24, ink, 'sans')}</g>`
  const labels = times(4, s => {
    const f = i => (i + 0.5) * size
    return (
      pin([x + f(s), 72], s, pigments[s], true, 17, 20) +
      pin([x - 36, y + f(s)], s, pigments[s], true, 17, 20)
    )
  })
  const squares = each(cells, (row, i) =>
    each(row, (n, j) => {
      const u = x + j * size,
        w = y + i * size,
        cx = u + size / 2,
        cy = w + size / 2
      const c = i === j ? copper : blue
      const disk = n ? `<g opacity=".20">${circ([cx, cy], 42 * Math.sqrt(n / 36), c)}</g>` : ''
      return `<rect x="${u}" y="${w}" width="${size}" height="${size}" stroke="${faint}" fill="${i === j ? '#f4e3d4' : paper}"/>
      ${disk}${text(cx, cy + 8, fraction(n), 23, n ? ink : gray)}`
    })
  )
  return frame(
    label,
    heading +
      labels +
      squares +
      text(328, 522, 'Match probability  ' + fraction(probability, 1), 22, copper, 'sans')
  )
}

function grid(mode, state) {
  const certificateView = mode === 'face'
  const current = rules[state.miss]
  const record = group(current.index)[state.member] ?? group(current.index)[0]
  const inspector = mode === 'extra'
  const flip = inspector && state.flip
  const played = inspector ? paperPlan.slice() : record.plan
  if (flip) played[0] = 2
  const lookup = new Map(rules.map(r => [10 * r.i + r.j, r]))
  const x = 119,
    y = 60,
    d = 43
  const head =
    text(336, 24, 'Bob’s question', 22, ink, 'sans') +
    `<g transform="translate(27 275) rotate(-90)">${text(0, 0, 'Alice’s question', 22, ink, 'sans')}</g>`
  const title = inspector
    ? `Alice’s answer to question zero is ${played[0]}. The two answers ${flip ? 'differ' : 'match'} on ${pair({ i: 0, j: 9 })}, which is unscored.`
    : certificateView
      ? `Plan ${record.row} misses only ${pair(current)}.`
      : `All ${quantumWins} tested cells pass.`
  const sideLabels = times(
    10,
    i => text(x + d * (i + 0.5), 49, i, 19, gray) + text(91, y + d * (i + 0.5) + 7, i, 19, gray)
  )
  const cells = times(100, k => {
    const i = Math.floor(k / 10),
      j = k % 10,
      u = x + d * (j + 0.5),
      v = y + d * (i + 0.5)
    const rule = lookup.get(k)
    const same = played[i] === played[10 + j],
      highlight = inspector && k === 9
    const fail = rule && (inspector || certificateView) && !evaluation(played, rule)
    const marker = rule ? (rule.equal ? '=' : '≠') : same ? '=' : '≠'
    const color = rule ? (rule.equal ? copper : blue) : gray
    return `<g${rule && certificateView ? ` data-select-miss="${rule.index}"` : ''}><rect x="${u - d / 2}" y="${v - d / 2}" width="${d}" height="${d}" stroke="${faint}" fill="${rule ? '#e4e9f2' : paper}"/>
      ${rule || highlight ? circ([u, v], 16, fail ? '#982814' : highlight ? green : color) : ''}
      ${rule || inspector || certificateView ? text(u, v + 8, marker, 21, rule || highlight ? paper : gray, 'sans') : ''}
      ${fail ? circ([u, v], 19.5, 'none', '#982814', 2) : ''}</g>`
  })
  return frame(
    title,
    head +
      sideLabels +
      cells +
      text(
        334,
        526,
        inspector
          ? 'Cell (0, 9) is unscored'
          : certificateView
            ? 'One miss in 42 tests'
            : '6 matches · 36 differences',
        22,
        ink,
        'sans'
      )
  )
}

export const initialState = () => ({
  test: 0,
  plan: paperPlan.slice(),
  focus: 11,
  graph: 0,
  branch: 0,
  chance: 2,
  miss: 0,
  member: 0,
  flip: false,
})
export function plate(mode, state) {
  if (['rules', 'plan', 'join'].includes(mode)) return game(mode, state)
  if (mode === 'graph') return graph(state.graph)
  if (mode === 'branches') return deadEnd(state.branch)
  if (mode === 'quantum') return joint(state.chance)
  return grid(mode, state)
}

// During the six joins there are still two endpoint lists. A line ends on
// the moving copies of its original questions until both have arrived.
export function joinFrame(t) {
  const pos = (k, i) => {
    const a = line(k, i),
      b = place[questions[k][i]]
    return a.map((v, j) => +(v + (b[j] - v) * t).toFixed(2))
  }
  const lines = each(rules, r => {
    const a = pos(0, r.i),
      b = pos(1, r.j)
    const special = r.left === 13 || r.right === 13
    return span(a, b, r.equal ? copper : special ? gold : blue, r.equal ? 3 : special ? 2.45 : 1.55)
  })
  const dots = times(2, k =>
    each(questions[k], (v, i) => pin(pos(k, i), v, v === 13 ? gold : blue, v === 13, 20, 22))
  )
  return frame('Joining six pairs of questions into six vertices', lines + dots)
}
