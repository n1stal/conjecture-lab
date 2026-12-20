import {
  areaId, bellId, centroidId, coinId, floodingId, franklId, triplesId,
  bellTests, chebyshev, coinChange, factorsOf3, flood, petalPoint, setNames, setOrder, unionClosure,
} from './models.mjs'
import { ecclesId, ecclesPlot } from './eccles.mjs'

const ink = 'var(--figure-ink)', paper = 'var(--figure-paper)'
const blue = 'var(--figure-blue)', orange = 'var(--figure-orange)', teal = 'var(--figure-teal)'
const gold = 'var(--figure-gold)', wire = 'var(--figure-wire)', guide = 'var(--figure-guide)'
const round = value => Math.round(value * 100) / 100
const tau = 2 * Math.PI
const repeat = (size, fn) => Array.from({ length: size }, (_, i) => fn(i)).join('')
const at = (angle, distance) => [
  round(200 + distance * Math.cos(angle)),
  round(200 + distance * Math.sin(angle)),
]
const point = ([x, y], scale) => [round(200 + scale * x), round(200 - scale * y)]
const line = ([x, y], [a, b], color, width = 1, attrs = '') =>
  `<path d="M${x} ${y}L${a} ${b}" stroke="${color}" stroke-width="${width}" ${attrs}/>`
const dot = ([x, y], radius, color, attrs = '') =>
  `<circle cx="${x}" cy="${y}" r="${round(radius)}" fill="${color}" ${attrs}/>`
const ring = (radius, color, attrs = '') => dot([200, 200], radius, 'none', `stroke="${color}" ${attrs}`)
const label = ([x, y], text, size, color = ink, font = 'mono') =>
  `<text x="${x}" y="${y}" fill="${color}" text-anchor="middle" dominant-baseline="central" font-size="${size}" font-family="var(--${font}, ${font === 'mono' ? 'monospace' : font})" pointer-events="none">${text}</text>`

function axes(radius, ticks) {
  return line([8, 200], [392, 200], guide) + line([200, 8], [200, 392], guide) +
    repeat(ticks, i => {
      const angle = tau * i / ticks
      const length = i % 4 === 0 ? 9 : 4
      return line(at(angle, radius + 2), at(angle, radius + length + 2), wire, 1.15)
    })
}

function arrow(start, end, reverse, toSource) {
  const x = end[0] - start[0], y = end[1] - start[1]
  const angle = round(Math.atan2(y, x) * 360 / tau)
  const length = round(Math.hypot(x, y) - (toSource ? 11 : 8))
  const offset = reverse ? 3.5 : 0
  return `<g transform="translate(${start.join(' ')}) rotate(${angle}) translate(0 ${offset})">
    ${line([5, 0], [length - 4, 0], blue, 2.2)}
    <path d="M${length} 0l-7.5 -3.8v7.6z" fill="${blue}"/>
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
  const network = edges.map(([a, b]) => line(nodes[a], nodes[b], wire, 1.65)).join('')
  const sends = active.map(([a, b]) =>
    arrow(nodes[a], nodes[b], active.some(([u, v]) => u === b && v === a), sources.includes(b))).join('')
  const vertices = nodes.map((p, i) => {
    if (sources.includes(i)) return dot(p, 9.5, paper, `stroke="${orange}" stroke-width="1.8"`) + dot(p, 6.5, orange)
    const receiving = active.some(([, b]) => b === i)
    return dot(p, 5.2, receiving ? blue : paper, `stroke="${receiving ? blue : ink}" stroke-width="1.85"`)
  }).join('')
  const center = label([200, 143], 'ROUND', small ? 19 : 16, blue) +
    label([200, 204], r, 70, ink, 'serif') +
    label([200, 251], `${active.length} messages`, small ? 20 : 17)
  return [network + sends + vertices + center,
    `Round ${r}. ${active.length} directed messages on ${nodes.length} vertices. ${k} sources are orange.`]
}

function board({ strategy, test }, small) {
  const selected = bellTests[test - 1]
  const step = small ? 36 : 34
  const start = small ? 38 : 69
  const coord = i => start + i * step
  const legend = small ? '' :
    label([222, 10], 'BOB', 17) +
    `<g transform="translate(11 222) rotate(-90)">${label([0, 0], 'ALICE', 17)}</g>` +
    dot([coord(selected.j), 36], 13, ink) + dot([36, coord(selected.i)], 13, ink) +
    repeat(10, i => label([coord(i), 36], i, 18, selected.j === i ? paper : ink) +
      label([36, coord(i)], i, 18, selected.i === i ? paper : ink))
  const grid = repeat(10, i => repeat(10, j => {
    const x = coord(j), y = coord(i)
    const index = bellTests.findIndex(p => p.i === i && p.j === j)
    const pair = bellTests[index]
    const passed = pair && Boolean(pair[strategy]) === pair.equal
    const fill = pair ? (passed ? blue : orange) : 'var(--figure-idle)'
    const hit = pair && !small ? ` data-test="${index + 1}"` : ''
    // Paint the gutters inside the cells so the full pitch is a tap target.
    return `<g transform="translate(${x} ${y})"${hit}>
      <rect x="${-step / 2}" y="${-step / 2}" width="${step}" height="${step}"
        fill="${fill}" stroke="${paper}" stroke-width="3" pointer-events="fill"/>
      ${pair && !passed ? `<path d="M${-step / 2} ${-step / 2}h12l-12 12Z" fill="${paper}" pointer-events="none"/>` : ''}
      ${pair ? label([0, 0], pair.equal ? '=' : '≠', 23, paper) : ''}
    </g>`
  }))
  const focus = small ? '' :
    `<rect x="${coord(selected.j) - step / 2}" y="${coord(selected.i) - step / 2}"
      width="${step}" height="${step}" fill="none" stroke="${ink}" stroke-width="2" pointer-events="none"/>`
  return [legend + grid + focus,
    'Rows are Alice’s inputs, columns are Bob’s. Blue cells pass, orange cells fail. Gray cells are untested.']
}

function rosette({ n, t }, small) {
  const scale = small ? 166 : 132
  const prefix = small ? 'thumb-petal' : 'plot-petal'
  const contour = (level, i, zoom = 1, center = 0) => {
    const samples = 112
    const d = 'M' + Array.from({ length: samples }, (_, j) => {
      const [x, y] = petalPoint(n, level, tau * j / samples)
      return point([x - center, y], zoom * scale).join(' ')
    }).join('L') + 'Z'
    return `<path d="${d}" fill="${blue}" fill-opacity="${i ? .07 : .14}"
      stroke="${blue}" stroke-opacity="${i ? .68 : 1}" stroke-width="${i ? 1 : 2}"/>`
  }
  // Draw a single inverse branch, then apply n exact rotations.
  const levels = [t, t * 0.82, t * 0.62, t * 0.4]
  const path = levels.map((level, i) => contour(level, i)).join('')
  const grid = axes(scale, 48)
  const petals = repeat(n, i =>
    `<use href="#${prefix}" transform="rotate(${i * 360 / n} 200 200)"/>`)
  const root = p => dot(p, 4, orange, `stroke="${paper}" stroke-width="1.25"`)
  const key = small ? '' : root([14, 17]) + label([46, 17], 'Root', 17, ink, 'sans') +
    line([283, 17], [309, 17], wire, 1.4, 'stroke-dasharray="4 4"') +
    label([353, 19], '|z| = 1', 21, ink, 'serif')
  const roots = repeat(n, i => {
    const p = at(tau * i / n, scale)
    return n > 20 ? dot(p, 1.9, orange) : root(p)
  })
  // Keep the shape legible as a component shrinks below a few screen pixels.
  const left = (1 - t) ** (1 / n), right = (1 + t) ** (1 / n)
  const zoom = Math.floor(72 / (scale * (right - left)))
  const center = (left + right) / 2
  const inset = !small && zoom >= 2
    ? dot([200, 200], 66, paper, `stroke="${wire}" stroke-width="1.2"`) +
      `<g transform="translate(0 -10)">${levels.map((level, i) => contour(level, i, zoom, center)).join('')}
       ${root(point([1 - center, 0], zoom * scale))}</g>` +
      label([200, 242], `Zoom ×${zoom}`, 16)
    : dot([200, 200], 2.5, ink)
  return [
    `<defs><g id="${prefix}">${path}</g></defs>` + grid +
    ring(scale, wire, 'stroke-dasharray="4 4" stroke-width="1.4"') + petals + roots + inset + key,
    `${n} separate regions around equally spaced roots on the unit circle at level ${t}.`,
  ]
}

function lobes({ n, level }, small) {
  const scale = small ? 103 : 75
  const { bound, roots, point: sample, gap } = chebyshev(n, level)
  const radius = scale * bound
  const grid = axes(radius, 48)
  const outline = ring(radius, orange, 'stroke-width="1.8" stroke-dasharray="6 4"')
  const hatch = small ? 'thumb-hatch' : 'plot-hatch'
  const pattern = `<defs><pattern id="${hatch}" patternUnits="userSpaceOnUse" width="6" height="6" patternTransform="rotate(32)">
    <rect width="6" height="6" fill="var(--figure-pale)"/>
    <path d="M3 0V6" stroke="${teal}" stroke-width="1" stroke-opacity=".5"/>
  </pattern></defs>`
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
    return `<path d="M${path}Z" fill="url(#${hatch})" stroke="${teal}" stroke-width="2"/>`
  }).join('')
  const markers = roots.map(x => dot(point([x, 0], scale), n > 6 ? 2.8 : 4.4, teal, `stroke="${paper}" stroke-width="1.15"`)).join('')
  const top = round(200 - radius)
  // Keep the radius off the imaginary axis. For even degrees the separating
  // line lies on that axis when the roots are moved apart.
  const extent = `<g transform="rotate(-30 200 200)">
      ${line([200, 200], [200, top], orange, 1.6)}
      <path d="M195 ${top + 9}l5 -9 5 9" fill="none" stroke="${orange}" stroke-width="1.6"/>
    </g>` + label(at(-3 * Math.PI / 4, radius * .8), 'R', small ? 28 : 23, orange, 'serif')
  const separator = gap === null ? '' : `<g transform="translate(${round(200 + gap * scale)})">
    <rect x="-20" width="40" height="24" fill="${paper}"/>
    ${label([0, 12], 'Gap', 17, orange, 'sans')}
    ${line([0, 25], [0, 384], orange, 2.2, 'stroke-dasharray="2 4"')}
  </g>`
  return [pattern + grid + outline + region + extent + markers + separator,
    `The ${n} roots are collinear. ${level === 1 ? 'The lobes touch and reach the circle.' :
      level < 1 ? 'The lobes separate and extend beyond the circle.' : 'The region lies inside the circle.'}`]
}

function sieve({ x }, small) {
  // Use the same first 81 integers in the plate and the live example.
  const grid = repeat(81, i => {
    const p = [200 + (i % 9 - 4) * 43, 200 + (Math.floor(i / 9) - 4) * 43]
    const value = i + 1
    const kept = factorsOf3(value) % 2 === 0
    const active = value === x || value === 2 * x || value === 3 * x
    const color = kept ? teal : orange
    if (small && !active) return dot(p, 10, kept ? teal : 'none', `stroke="${color}" stroke-width="2"`)
    const outline = kept ? '' : dot(p, 19.5, 'none', `stroke="${orange}" stroke-width="1.6" stroke-dasharray="3 3"`)
    return outline + dot(p, kept ? 18.5 : 16.5, active ? color : kept ? 'var(--figure-pale)' : 'none') +
      label(p, value, small ? 21 : 18, active ? paper : kept ? ink : orange)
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
      edges += line(coords[i], coords[i | bit], on ? blue : wire, on ? 2.25 : 1.35)
    }
    const chosen = selected.includes(i)
    const implied = family.has(i) && !chosen
    const hit = small ? '' : ` data-set="${i}"`
    const fill = chosen ? blue : implied ? 'var(--figure-implied)' : paper
    const stroke = chosen ? blue : implied ? orange : wire
    const color = chosen ? paper : implied ? orange : 'var(--figure-muted)'
    vertices += `<g${hit}>` +
      dot(coords[i], 38, fill, `stroke="${stroke}" stroke-width="1.6"${family.has(i) ? '' : ' stroke-dasharray="4 4"'}`) +
      label([coords[i][0], coords[i][1] + 2], setNames[i], i === 7 ? 21 : 24, color, 'serif') + '</g>'
  }
  const names = setOrder.filter(i => family.has(i)).map(i => setNames[i])
  return [edges + vertices, names.length ? `The closed family contains ${names.join(', ')}.` : 'The family is empty.']
}

// Reuse the engraved rim and face. Keep the two dies distinct when a gallery
// thumbnail and an open dialog share the same document.
function coinDie(id) {
  return `<defs><g id="${id}" stroke="${gold}" fill="none">
    <circle cy="3" r="49" fill="#c69a56" stroke-width="1.6"/>
    <circle r="49" fill="#f3e3b9" stroke-width="1.8"/>
    <circle r="45" stroke-width="4" stroke-dasharray="1.2 2.727"/>
    <circle r="41" fill="#fbf1d8" stroke-width="1.5"/>
    <circle r="38" stroke-width=".75"/>
    ${repeat(2, i => `<g transform="rotate(${i * 180})">
      <path d="M-20 -26Q-14 -31 -6 -32M6 -32Q14 -31 20 -26" stroke-width="1.2"/>
      <path d="M-3 -32L0 -35 3 -32 0 -29Z" fill="${gold}"/>
    </g>`)}
  </g></defs>`
}

function payments(state, small) {
  const { greedy, optimal } = coinChange(state)
  const id = small ? 'thumb-coin' : 'plot-coin'
  function row(coins, top, name, color) {
    // Keep individual coins visible for short payments. For longer ones
    // show a stack with its exact multiplicity for each denomination.
    const groups = []
    for (const value of coins) {
      if (coins.length > 4 && groups.at(-1)?.value === value) groups.at(-1).count++
      else groups.push({ value, count: 1 })
    }
    const spacing = small ? 190 : Math.min(140, 400 / groups.length)
    const y = top + (small ? 100 : 96)
    const countLabel = `${coins.length} coin${coins.length === 1 ? '' : 's'}`
    const header = small ? '' : label([55, top + 18], name, 18) +
      line([110, top + 18], [267, top + 18], guide) + label([333, top + 18], countLabel, 20, color)
    const pieces = groups.map(({ value, count }, i) => {
      const x = 200 + (i - (groups.length - 1) / 2) * spacing
      const radius = Math.min(spacing * .38, small ? 72 : count > 1 ? 39 : 50)
      const scale = round(radius * (.87 + .03 * Math.log2(value + 1)) / 50)
      const face = `<use href="#${id}"/>`
      const layers = Math.min(3, count - 1)
      const stack = repeat(layers, j => `<use href="#${id}" y="${(layers - j) * 5}"/>`)
      const size = value >= 10 ? 44 : 56
      const plus = i ? label([x - spacing / 2, y], '+', small ? 34 : 24, ink) : ''
      return plus + `<g transform="translate(${x} ${y})">
        <g class="figure-coin" style="--coin-index:${i}">
          <g transform="scale(${scale})">${stack}${face}
            <text text-anchor="middle" y="${value >= 10 ? 15 : 19}" font-size="${size}" font-weight="550"
              font-family="var(--serif, serif)" fill="#54330e">${value}</text>
          </g>
          ${count > 1 ? label([0, 62], `×${count}`, 19) : ''}
        </g>
      </g>`
    }).join('')
    const sum = groups.map(({ value, count }) => count > 1 ? `${count} × ${value}` : value).join(' + ')
    return { shapes: header + pieces, description: `${countLabel}, ${sum}` }
  }
  const first = row(greedy, 0, 'GREEDY', greedy.length > optimal.length ? orange : teal)
  const second = row(optimal, small ? 200 : 175, 'OPTIMAL', teal)
  const divider = small ? line([-55, 200], [158, 200], guide) + label([200, 200], '=', 35) +
    line([242, 200], [455, 200], guide) : ''
  return [coinDie(id) + first.shapes + divider + second.shapes,
    `Make ${state.amount}. Greedy uses ${first.description}. One optimal payment uses ${second.description}.`]
}

const plots = {
  [ecclesId]: ecclesPlot,
  [floodingId]: graph, [bellId]: board, [areaId]: rosette,
  [centroidId]: lobes, [triplesId]: sieve, [franklId]: sets, [coinId]: payments,
}

export function plot(id, state, small = false) {
  const [shapes, description] = plots[id](state, small)
  // Narrow plates can trim the side margins of square plots. The payment
  // rows need the full width, including the first and last coins.
  const fit = id === coinId ? 'meet' : 'slice'
  const attrs = small ? `aria-hidden="true" viewBox="0 0 600 400" preserveAspectRatio="xMidYMid ${fit}"` :
    `role="img" aria-label="${description}" viewBox="0 0 400 ${id === coinId ? 350 : 400}"`
  return `<svg xmlns="http://www.w3.org/2000/svg" ${attrs} focusable="false" class="figure-${small ? 'thumbnail' : 'drawing'}">
    <g${small ? ' transform="translate(100)"' : ''}>${shapes}</g>
  </svg>`
}
