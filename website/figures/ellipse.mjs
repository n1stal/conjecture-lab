// An area-preserving map up to a constant Jacobian sends the ellipse to
// the unit disk. Each straight edge of the image of the square contributes
// triangles inside the disk and circular sectors outside it.
const { sqrt, PI, cos, sin, hypot, atan2 } = Math
const cross = (a, b) => a[0] * b[1] - a[1] * b[0]
const dot = (a, b) => a[0] * b[0] + a[1] * b[1]
const clamp = (x, lo, hi) => Math.min(hi, Math.max(lo, x))
const corners = [
  [-1, -1],
  [1, -1],
  [1, 1],
  [-1, 1],
]
export const areas = [2, PI, 4, 2 * PI, 8]
const labels = ['2', 'π', '4', '2π', '8']

function diskEdge(p, q) {
  const d = [q[0] - p[0], q[1] - p[1]]
  const a = dot(d, d),
    b = dot(p, d),
    c = dot(p, p) - 1
  const gap = b * b - a * c
  const at = t => [p[0] + t * d[0], p[1] + t * d[1]]
  const breaks = [0, 1]
  if (gap > 0)
    for (const t of [(-b - sqrt(gap)) / a, (-b + sqrt(gap)) / a]) {
      if (t > 0 && t < 1) breaks.splice(-1, 0, t)
    }
  let sum = 0
  for (let i = 1; i < breaks.length; i++) {
    const left = breaks[i - 1],
      right = breaks[i]
    const u = at(left),
      v = at(right),
      m = at((left + right) / 2)
    sum += dot(m, m) < 1 - 1e-14 ? cross(u, v) : atan2(cross(u, v), dot(u, v))
  }
  return sum / 2
}

export function overlap(area, ratio, offset, angle) {
  const a = sqrt((area * ratio) / PI),
    b = sqrt(area / (PI * ratio))
  const C = cos((angle * PI) / 180),
    S = sin((angle * PI) / 180)
  const polygon = corners.map(([x, y]) => [((x - offset) * C + y * S) / a, (y * C - (x - offset) * S) / b])
  const inside = Math.abs(offset) + hypot(a * C, b * S) <= 1 + 1e-12 && hypot(a * S, b * C) <= 1 + 1e-12
  const contains = polygon.every(p => dot(p, p) <= 1 + 1e-12)
  const measured = polygon.reduce((sum, p, i) => sum + diskEdge(p, polygon[(i + 1) % 4]), 0) * a * b
  const common = inside ? area : contains ? 4 : clamp(measured, 0, Math.min(area, 4))
  return { a, b, common, inside, contains, error: Math.max(0, area + 4 - 2 * common) }
}

// The square's four corners cut off four disjoint circular segments for
// 1 ≤ radius ≤ √2. Its symmetry forces a unique optimum to be a disk.
export function diskBest(area) {
  if (area <= PI || area >= 2 * PI) return Math.min(area, 4)
  const r = sqrt(area / PI)
  return area - 4 * (r * r * Math.acos(1 / r) - sqrt(r * r - 1))
}

const initial = { size: 2, shape: 146, position: 16, turn: -28 }
export function geometry({ size, shape, position, turn }) {
  const area = areas[size],
    ratio = shape / 100,
    offset = position / 100
  const fit = overlap(area, ratio, offset, turn)
  const best = diskBest(area)
  const unique = size > 0 && size < 4
  const optimal = fit.inside || fit.contains || (ratio === 1 && offset === 0)
  return {
    ...fit,
    area,
    ratio,
    offset,
    turn,
    unique,
    optimal,
    best,
    room: unique ? 0 : area < PI ? 1 - sqrt(area / PI) : sqrt(area / PI - 1) - 1,
  }
}

const fmt = x => x.toFixed(3)
const fixed = x => Math.round(x * 100) / 100
const copper = 'var(--figure-orange)',
  blue = 'var(--figure-blue)',
  paper = 'var(--figure-paper)'
// Hold the scale still as the ellipse moves. For the two largest areas
// pull back far enough to keep even the widest allowed figure in view.
const travel = 28
const unit = size => Math.min(115, 198 / (sqrt((areas[size] * 1.6) / PI) + travel / 100))
function drawing(state, small = false) {
  const g = geometry(state),
    { a, b, offset, turn } = g
  const id = 'ellipse-' + (small ? 'plate' : 'plot')
  const s = small ? 132 : unit(state.size)
  const x = 210 + offset * s
  const square = `<rect x="${210 - s}" y="${210 - s}" width="${2 * s}" height="${2 * s}"/>`
  const ellipse = `<ellipse rx="${s * a}" ry="${s * b}" transform="translate(${x} 210) rotate(${-turn})"/>`
  const ticks = Array.from({ length: 41 }, (_, i) => {
    const t = 10 + 10 * i,
      d = i % 5 ? 4 : 8
    return `M${t} 5v${d}M${t} 415v-${d}M5 ${t}h${d}M415 ${t}h-${d}`
  }).join('')
  const rings = Array.from({ length: 16 }, (_, i) => {
    const k = 1 - (i + 1) / 17
    return `<ellipse rx="${fixed(k * s * a)}" ry="${fixed(k * s * b)}"/>`
  }).join('')
  const opening = small
    ? '<svg class="figure-thumbnail" aria-hidden="true" focusable="false" viewBox="0 0 600 400"><g transform="translate(90 -10)">'
    : `<svg class="figure-drawing ellipse-drawing" viewBox="0 0 420 420"
      role="img" focusable="false" aria-label="Square of area four. Ellipse of area ${labels[state.size]}. Overlap ${fmt(g.common)} square units."><g>`
  return `${opening}
    <defs>
      <pattern id="${id}-shading" patternUnits="userSpaceOnUse" width="6" height="6" patternTransform="rotate(34)">
        <rect width="6" height="6" fill="var(--figure-implied)"/>
        <path d="M3 0V6" stroke="${copper}" stroke-width="1.25" opacity=".8"/>
      </pattern>
      <clipPath id="${id}-square">${square}</clipPath>
    </defs>
    <g fill="none" stroke="var(--figure-guide)" stroke-width="1">
      ${small ? '' : `<path d="${ticks}"/>`}
      <path d="M210 7V369M7 210H413" stroke-dasharray="4 7"/>
    </g>
    <g fill="url(#${id}-shading)">${square}${ellipse}</g>
    <g clip-path="url(#${id}-square)">
      <g fill="var(--figure-wash)">${ellipse}</g>
      <g transform="translate(${x} 210) rotate(${-turn})" fill="none" stroke="${blue}" stroke-width="1" opacity=".46">
        ${rings}
        <path d="M${-a * s} 0H${a * s}M0 ${-b * s}V${b * s}" stroke-dasharray="5 6"/>
      </g>
    </g>
    <g stroke="var(--figure-ink)" fill="none" stroke-width="2.1">${square}</g>
    <g fill="none" stroke="${blue}" stroke-width="2.7">${ellipse}</g>
    ${
      small
        ? ''
        : `<g transform="translate(210 390)" stroke="var(--figure-wire)" fill="none" stroke-width="1">
      <path d="M-${s} -6v12m0 -6H-23M${s} -6v12m0 -6H23"/>
      <text x="0" y="7" stroke="none" fill="var(--figure-muted)" font-family="var(--serif,serif)"
        font-size="24" text-anchor="middle">2</text>
    </g>`
    }
    <path d="M193 210H227M210 193V227" stroke="var(--figure-ink)" stroke-width="1.35"/>
    <circle cx="${x}" cy="210" r="8" fill="${blue}" stroke="${paper}" stroke-width="2.5"/>
  </g></svg>`
}

function describe(g) {
  if (g.unique) {
    if (g.optimal)
      return 'This centered disk gives the greatest overlap. Every other ellipse of this area does worse.'
    if (g.best - g.common < 0.001)
      return 'The centered disk gains less than 0.001 square unit. It is still the unique best fit.'
    return (
      'A centered disk would cover ' +
      fmt(g.best) +
      ' square units, gaining ' +
      fmt(g.best - g.common) +
      ' over this ellipse.'
    )
  }
  if (g.inside)
    return (
      'The whole ellipse fits. A disk this size can slide about ' +
      fmt(g.room) +
      ' from the center without losing any overlap.'
    )
  if (g.contains)
    return (
      'The whole square fits. A disk this size can slide about ' +
      fmt(g.room) +
      ' horizontally and still cover every corner.'
    )
  return g.area < PI
    ? 'Part of the ellipse sticks out. A centered disk fits with room to slide.'
    : 'The ellipse misses part of the square. A centered disk would cover all four corners.'
}

function reading(state) {
  const g = geometry(state)
  const metric = (label, v) =>
    `<div><span class="figure-label">${label}</span><strong>${fmt(v)}</strong></div>`
  return `<div class="figure-metrics">${metric('Overlap', g.common)}${metric('Error', g.error)}</div>
    <p>${describe(g)}</p>`
}

function field(key, label, lo, hi, state) {
  const x = state[key]
  const shown = key === 'turn' ? x + '°' : (x / 100).toFixed(2)
  return `<label class="figure-field">
    <span class="figure-label"><span>${label}</span><span data-display="${key}">${shown}</span></span>
    <input type="range" min="${lo}" max="${hi}" step="1" value="${x}" aria-label="${label}"
      data-ellipse="${key}" style="--progress:${(100 * (x - lo)) / (hi - lo)}%">
  </label>`
}

function workspace() {
  return `<div class="figure-workspace ellipse-work">
    <div class="figure-plot ellipse-plot">${drawing(initial)}</div>
    <div class="figure-pane">
      <fieldset class="figure-controls script-only" disabled aria-label="Fit the ellipse">
        <span class="figure-label">Ellipse area</span>
        <div class="figure-choices ellipse-area">${labels.map((n, i) => `<button type="button" data-size="${i}" aria-pressed="${initial.size === i}">${n}</button>`).join('')}</div>
        ${field('shape', 'Axis ratio', 100, 160, initial)}
        ${field('turn', 'Angle', -45, 45, initial)}
        ${field('position', 'Shift', -travel, travel, initial)}
        <button type="button" class="ellipse-fit">Show best fit</button>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${reading(initial)}</div>
    </div>
  </div>`
}

function mount(figure) {
  const state = { ...initial }
  const plot = figure.querySelector('.ellipse-plot')
  const data = figure.querySelector('.figure-reading')
  const controls = figure.querySelector('fieldset')
  const inputs = [...controls.querySelectorAll('input')]
  const choices = [...controls.querySelectorAll('[data-size]')]
  const best = controls.querySelector('.ellipse-fit')
  function draw() {
    plot.innerHTML = drawing(state)
    data.innerHTML = reading(state)
    for (const input of inputs) {
      const key = input.dataset.ellipse
      const x = state[key]
      if (key === 'turn') input.disabled = state.shape === 100
      const text = key === 'turn' ? x + '°' : (x / 100).toFixed(2)
      input.value = x
      input.setAttribute('aria-valuetext', text)
      input.style.setProperty('--progress', (100 * (x - input.min)) / (input.max - input.min) + '%')
      controls.querySelector('[data-display="' + key + '"]').textContent = text
    }
    for (const item of choices)
      item.setAttribute('aria-pressed', String(Number(item.dataset.size) === state.size))
    best.textContent = buttonLabel()
  }
  function buttonLabel() {
    if (state.position !== 0 || state.shape !== 100) return 'Show best fit'
    return geometry(state).unique ? 'Try a tilted ellipse' : 'Slide to another best fit'
  }
  controls.addEventListener('focusin', event => {
    if (!event.target.matches(':focus-visible') || getComputedStyle(plot).position !== 'sticky') return
    const box = event.target.getBoundingClientRect()
    if (box.top < plot.getBoundingClientRect().bottom + 4) event.target.scrollIntoView({ block: 'start' })
  })
  controls.addEventListener('input', event => {
    const key = event.target.dataset.ellipse
    if (!Object.hasOwn(state, key)) return
    state[key] = event.target.valueAsNumber
    draw()
  })
  controls.addEventListener('click', event => {
    const button = event.target.closest('button')
    if (button === best) {
      if (state.position === 0 && state.shape === 100) {
        if (geometry(state).unique) Object.assign(state, { ...initial, size: state.size })
        else state.position = 16
      } else Object.assign(state, { shape: 100, turn: 0, position: 0 })
    } else if (button?.hasAttribute('data-size')) {
      Object.assign(state, { size: Number(button.dataset.size), shape: 100, turn: 0, position: 0 })
    } else return
    draw()
  })
  let drag
  plot.addEventListener('pointerdown', event => {
    if (!event.isPrimary || event.button !== 0 || drag) return
    const box = plot.querySelector('svg').getBoundingClientRect()
    const scale = unit(state.size)
    drag = {
      id: event.pointerId,
      x: event.clientX,
      y: event.clientY,
      horizontal: event.pointerType !== 'touch',
      from: state.position,
      sensitivity: 42000 / (scale * box.width),
    }
    plot.setPointerCapture(event.pointerId)
  })
  plot.addEventListener('pointermove', event => {
    if (event.pointerId !== drag?.id) return
    if (!drag.horizontal) {
      // A slight sideways drift while scrolling must not move the ellipse.
      const distance = Math.abs(event.clientX - drag.x)
      if (distance < Math.max(5, Math.abs(event.clientY - drag.y))) return
      drag.horizontal = true
    }
    const x = clamp(Math.round(drag.from + (event.clientX - drag.x) * drag.sensitivity), -travel, travel)
    if (x === state.position) return
    state.position = x
    draw()
  })
  for (const name of ['lostpointercapture', 'pointerup', 'pointercancel']) {
    plot.addEventListener(name, event => {
      if (drag?.id === event.pointerId) drag = null
    })
  }
  controls.disabled = false
  draw()
}

export const ellipse = {
  id: 'unique-best-ellipsoid',
  title: 'How much of a square can an ellipse cover?',
  intro:
    'The square has side two. Blue marks the overlap. Orange stripes mark the error, where the shapes disagree.<span class="script-only"> Drag the ellipse sideways or change its proportions.</span>',
  foot: 'With the area fixed, each extra unit of overlap removes two units of error. The centered disk is the only best fit from area π to 2π inclusive. Outside that interval several ellipses tie. This square illustrates the symmetric planar case proved by Bochi. The preprint treats general convex bodies.',
  plate: () => drawing(initial, true),
  workspace,
  mount,
}
