import {
  areaId, bellId, centroidId, floodingId, franklId, triplesId,
  bellTests, chebyshev, factorsOf3, flood, petalPoint, setNames, setOrder, unionClosure,
} from './models.mjs'

const ink = 'var(--figure-ink)', paper = 'var(--figure-paper)', rule = 'var(--figure-line)'
const blue = 'var(--figure-blue)', orange = 'var(--figure-orange)', teal = 'var(--figure-teal)'
const gold = 'var(--figure-gold)'
const round = value => Math.round(value * 100) / 100
const tau = 2 * Math.PI
const repeat = (size, fn) => Array.from({ length: size }, (_, i) => fn(i)).join('')
const at = (angle, distance) => [
  round(200 + distance * Math.cos(angle)),
  round(200 + distance * Math.sin(angle)),
]
const point = ([x, y], scale) => [round(200 + scale * x), round(200 - scale * y)]
const line = ([x, y], [a, b], color = rule, width = 1, attrs = '') =>
  `<path d="M${x} ${y}L${a} ${b}" stroke="${color}" stroke-width="${width}" ${attrs}/>`
const dot = ([x, y], radius, color, attrs = '') =>
  `<circle cx="${x}" cy="${y}" r="${round(radius)}" fill="${color}" ${attrs}/>`
const ring = (radius, color, attrs = '') => dot([200, 200], radius, 'none', `stroke="${color}" ${attrs}`)
const label = ([x, y], text, size, color = ink, font = 'mono') =>
  `<text x="${x}" y="${y}" fill="${color}" text-anchor="middle" dominant-baseline="central" font-size="${size}" font-family="var(--${font}, ${font === 'mono' ? 'monospace' : font})">${text}</text>`

function axes(radius, ticks) {
  return line([8, 200], [392, 200]) + line([200, 8], [200, 392]) +
    repeat(ticks, i => {
      const angle = tau * i / ticks
      const length = i % 4 === 0 ? 8 : 3
      return line(at(angle, radius), at(angle, radius + length), 'var(--figure-wire)')
    })
}

function arrow(start, end, reverse) {
  const x = end[0] - start[0], y = end[1] - start[1]
  const angle = round(Math.atan2(y, x) * 360 / tau)
  const length = round(Math.hypot(x, y) - 8)
  const offset = reverse ? 3 : 0
  return `<g transform="translate(${start.join(' ')}) rotate(${angle}) translate(0 ${offset})">
    ${line([6, 0], [length, 0], blue, 2)}
    <path d="M${length} 0l-6 -3.2v6.4z" fill="${blue}"/>
    <path class="figure-pulse" display="none" d="M6 0H${length - 4}" fill="none" pathLength="100"
      stroke="${orange}" stroke-width="4" stroke-linecap="round" stroke-dasharray="0.5 104"/>
  </g>`
}

function graph({ k, round: r }, small) {
  const { sources, edges, rounds } = flood(k)
  const active = rounds[r - 1]
  const nodes = []
  const gap = Math.PI / 7
  const step = (tau - gap) / (5 * k - 1)
  for (let i = 0; i < k; i++) {
    const start = -Math.PI / 2 + gap / 2 + i * 5 * step
    for (let j = 0; j < 5; j++) nodes.push(at(start + j * step, 177))
    nodes.push(at(start + 2 * step, 177 - step * 170))
  }
  const network = edges.map(([a, b]) => line(nodes[a], nodes[b], 'var(--figure-wire)', 1.8)).join('')
  const halos = sources.map(i => dot(nodes[i], 11, 'var(--figure-implied)')).join('')
  const sends = active.map(([a, b]) =>
    arrow(nodes[a], nodes[b], active.some(([u, v]) => u === b && v === a))).join('')
  const vertices = nodes.map((p, i) => {
    if (sources.includes(i)) return dot(p, 6, orange)
    const receiving = active.some(([, b]) => b === i)
    return dot(p, 5, receiving ? blue : paper, `stroke="${receiving ? blue : ink}" stroke-width="1.8"`)
  }).join('')
  const center = small ? '' :
    label([200, 147], 'ROUND', 13) +
    label([200, 190], r, 62, ink, 'serif') +
    label([200, 241], `${active.length} messages`, 15)
  return [network + halos + sends + vertices + center,
    `Round ${r}. ${active.length} directed messages on ${nodes.length} vertices. ${k} sources are orange.`]
}

function board({ strategy, test }, small) {
  const selected = bellTests[test - 1]
  const step = small ? 36 : 33
  const start = small ? 38 : 70
  const coord = i => start + i * step
  const size = step - 3
  const legend = small ? '' :
    label([218, 10], 'BOB', 13) +
    `<g transform="translate(11 218) rotate(-90)">${label([0, 0], 'ALICE', 13)}</g>` +
    repeat(10, i => label([coord(i), 36], i, 16, selected.j === i ? blue : ink) +
      label([36, coord(i)], i, 16, selected.i === i ? blue : ink))
  const grid = repeat(10, i => repeat(10, j => {
    const x = coord(j), y = coord(i)
    const index = bellTests.findIndex(p => p.i === i && p.j === j)
    const pair = bellTests[index]
    const passed = pair && Boolean(pair[strategy]) === pair.equal
    const fill = pair ? (passed ? blue : orange) : 'var(--figure-idle)'
    const hit = pair && !small ? ` data-test="${index + 1}"` : ''
    return `<g transform="translate(${x} ${y})"${hit}>
      <rect x="${-size / 2}" y="${-size / 2}" width="${size}" height="${size}" fill="${fill}"/>
      ${pair ? label([0, 0], pair.equal ? '=' : '≠', 20, paper) : ''}
    </g>`
  }))
  const focus = small ? '' :
    `<rect x="${coord(selected.j) - step / 2}" y="${coord(selected.i) - step / 2}"
      width="${step}" height="${step}" fill="none" stroke="${ink}" stroke-width="2.5" pointer-events="none"/>`
  return [legend + grid + focus,
    'Rows are Alice’s inputs, columns are Bob’s. Blue cells pass, orange cells fail. Gray cells are untested.']
}

function rosette({ n, t }, small) {
  const scale = small ? 159 : 132
  const color = small ? gold : blue
  const prefix = small ? 'thumb-petal' : 'plot-petal'
  const contour = (level, i, zoom = 1, center = 0) => {
    const samples = 112
    const d = 'M' + Array.from({ length: samples }, (_, j) => {
      const [x, y] = petalPoint(n, level, tau * j / samples)
      return point([x - center, y], zoom * scale).join(' ')
    }).join('L') + 'Z'
    return `<path d="${d}" fill="${color}" fill-opacity="${i ? 0.085 : 0.14}"
      stroke="${color}" stroke-opacity="${i ? 0.54 : 1}" stroke-width="${i ? 0.8 : 1.7}"/>`
  }
  // Draw a single inverse branch, then apply n exact rotations.
  const levels = [t, t * 0.82, t * 0.62, t * 0.4]
  const path = levels.map((level, i) => contour(level, i)).join('')
  const grid = small ? '' : axes(scale, 48)
  const petals = repeat(n, i =>
    `<use href="#${prefix}" transform="rotate(${i * 360 / n} 200 200)"/>`)
  const roots = repeat(n, i => dot(at(tau * i / n, scale), n > 20 ? 2 : 3.2, color))
  // Keep the shape legible as a component shrinks below a few screen pixels.
  const left = (1 - t) ** (1 / n), right = (1 + t) ** (1 / n)
  const zoom = Math.floor(72 / (scale * (right - left)))
  const center = (left + right) / 2
  const inset = !small && zoom >= 2
    ? dot([200, 200], 63, paper, `stroke="${rule}"`) +
      `<g transform="translate(0 -10)">${levels.map((level, i) => contour(level, i, zoom, center)).join('')}
       ${dot(point([1 - center, 0], zoom * scale), 3.2, color)}</g>` +
      label([200, 243], `Zoom ×${zoom}`, 13)
    : dot([200, 200], 2.5, ink)
  return [
    `<defs><g id="${prefix}">${path}</g></defs>` + grid +
    ring(scale, '#959e9f', 'stroke-dasharray="3 4"') + petals + roots + inset,
    `${n} separate regions around equally spaced roots on the unit circle at level ${t}.`,
  ]
}

function lobes({ n, level }, small) {
  const scale = small ? 103 : 75
  const { bound, roots, point: sample, gap } = chebyshev(n, level)
  const grid = small ? '' : axes(scale * bound, 48)
  const outline = ring(scale * bound, orange, 'stroke-width="1.5" stroke-dasharray="5 4"')
  // When the level exceeds one the arcs join above and below the real axis.
  // Otherwise close each lobe separately so no artificial line joins them.
  const samples = 60
  const arc = j => Array.from({ length: samples + 1 }, (_, i) => {
    const v = (1 - Math.cos(Math.PI * i / samples)) / 2
    return point(sample(j, v), scale)
  })
  const arcs = Array.from({ length: n }, (_, j) => arc(j))
  const region = (level > 1 ? [arcs.flat()] : arcs).map(top => {
    const bottom = top.slice().reverse().map(([x, y]) => [x, round(400 - y)])
    const path = [...top, ...bottom].map(p => p.join(' ')).join('L')
    return `<path d="M${path}Z" fill="${teal}" fill-opacity=".19" stroke="${teal}" stroke-width="1.7"/>`
  }).join('')
  const markers = roots.map(x => dot(point([x, 0], scale), n > 6 ? 2.5 : 3.8, teal, `stroke="${paper}" stroke-width="1"`)).join('')
  const top = [200, round(200 - scale * bound - 18)]
  const extent = small ? '' : dot(top, 11, paper) + label(top, 'R', 18, orange, 'serif')
  const separator = gap === null ? '' :
    line(point([gap, 2.45], scale), point([gap, -2.45], scale), orange, 2, 'stroke-dasharray="2 4"')
  return [grid + outline + region + markers + separator + extent,
    `The ${n} roots are collinear. ${level === 1 ? 'The lobes touch and reach the circle.' :
      level < 1 ? 'The lobes separate and extend beyond the circle.' : 'The region lies inside the circle.'}`]
}

function sieve({ x }, small) {
  const cols = small ? 23 : 9
  const rows = small ? 15 : 9
  const step = small ? 24 : 43
  const grid = repeat(cols * rows, i => {
    const p = [200 + (i % cols - (cols - 1) / 2) * step,
      200 + (Math.floor(i / cols) - (rows - 1) / 2) * step]
    const value = i + 1
    const kept = factorsOf3(value) % 2 === 0
    const active = value === x || value === 2 * x || value === 3 * x
    const color = kept ? teal : orange
    if (small) return dot(p, kept ? 6.5 : 6, kept ? color : 'none', `stroke="${color}" stroke-width="1.8"`)
    return dot(p, 19, active ? color : kept ? 'var(--figure-pale)' : 'none',
      kept || active ? '' : `stroke="${orange}" stroke-width="1.2" stroke-dasharray="2 3"`) +
      label(p, value, 18, active ? paper : kept ? ink : orange)
  })
  return [grid, `Numbers 1 to 81. Multiples of 3 with an odd number of factors of 3 are excluded.
    The highlighted triple is ${x}, ${2 * x}, ${3 * x}.`]
}

function sets({ selected }, small) {
  const coords = [
    [200, 42], [54, 145], [200, 145], [54, 255],
    [346, 145], [200, 255], [346, 255], [200, 358],
  ]
  const { family } = unionClosure(selected)
  let edges = '', vertices = ''
  for (const i of setOrder) {
    for (const bit of [1, 2, 4]) {
      if (i & bit) continue
      const on = family.has(i) && family.has(i | bit)
      edges += line(coords[i], coords[i | bit], on ? blue : rule, on ? 2 : 1.4)
    }
    const chosen = selected.includes(i)
    const implied = family.has(i) && !chosen
    const hit = small ? '' : ` data-set="${i}"`
    const fill = chosen ? blue : implied ? 'var(--figure-implied)' : paper
    const stroke = chosen ? blue : implied ? orange : '#919b9c'
    const color = chosen ? paper : implied ? orange : 'var(--figure-muted)'
    vertices += `<g${hit}>` +
      dot(coords[i], 38, fill, `stroke="${stroke}" stroke-width="1.6"${family.has(i) ? '' : ' stroke-dasharray="4 4"'}`) +
      label(coords[i], setNames[i], i === 7 ? 16 : 18, color) + '</g>'
  }
  const names = setOrder.filter(i => family.has(i)).map(i => setNames[i])
  return [edges + vertices, names.length ? `The closed family contains ${names.join(', ')}.` : 'The family is empty.']
}

const plots = {
  [floodingId]: graph, [bellId]: board, [areaId]: rosette,
  [centroidId]: lobes, [triplesId]: sieve, [franklId]: sets,
}

export function plot(id, state, small = false) {
  const [shapes, description] = plots[id](state, small)
  const attrs = small ? 'aria-hidden="true" viewBox="0 0 600 400"' :
    `role="img" aria-label="${description}" viewBox="0 0 400 400"`
  return `<svg xmlns="http://www.w3.org/2000/svg" ${attrs} focusable="false" class="figure-${small ? 'thumbnail' : 'drawing'}">
    <g${small ? ' transform="translate(100)"' : ''}>${shapes}</g>
  </svg>`
}
