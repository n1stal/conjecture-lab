// Figure 15 in papers/symplectic-hexhouse-octagon/paper.tex, lines 105–118.
// For these two orbits every Cartesian coordinate is a multiple of 1/300.
// Keep integer ticks until display, including the comparison of ordered pairs.
export const unit = 300
export const vertices = [[0, 0], [6, 0], [6, 6], [3, 9], [1, 9], [0, 6]]
const edges = vertices.map(([x, y], i) => {
  const [u, v] = vertices[(i + 1) % vertices.length]
  return [u - x, v - y]
})
const sides = ['base', 'right wall', 'right slope', 'top', 'left slope', 'left wall']
const det = ([x, y], [u, v]) => x * v - y * u

// The chord from A follows B's edge direction. For a counterclockwise
// table the determinant is positive on entry and negative on exit.
// Intersect the open edge V + t E using t = det(A − V, D) / det(E, D).
function next(a, b) {
  const direction = edges[b.side]
  if (det(edges[a.side], direction) <= 0) throw Error('Expected a positive pair of sides')
  for (const [side, edge] of edges.entries()) {
    const d = det(edge, direction)
    if (d >= 0) continue
    const [u, v] = vertices[side]
    const n = det([a.x - unit * u, a.y - unit * v], direction)
    if (n <= unit * d || n >= 0) continue
    const x = unit * u + n * edge[0] / d
    const y = unit * v + n * edge[1] / d
    if (!Number.isSafeInteger(x) || !Number.isSafeInteger(y)) throw Error('Off the exact grid')
    return { x, y, side }
  }
  throw Error('The chord hits a corner')
}

function orbit(x) {
  const a = { x, y: 0, side: 0 }
  const b = { x: 6 * unit, y: 2 * unit, side: 1 }
  const path = [a, b]
  const at = (p, q) => p.x === q.x && p.y === q.y
  // The manuscript's certificate gives 84 as a common return time.
  for (let step = 1; step <= 84; step++) {
    path.push(next(path[step - 1], path[step]))
    if (at(path[step], a) && at(path[step + 1], b)) return path.slice(0, step)
  }
  throw Error('No return within the certified bound')
}

const first = '4.50', shifted = '4.51'
export const orbits = { [first]: orbit(450 * 3), [shifted]: orbit(451 * 3) }
const triple = (path, step) => [0, 1, 2].map(i => path[(step + i) % path.length])

// Every visit to the same two sides is a point in a second diagram.
// x is the abscissa on the floor, y the height on the right wall.
const lap = orbits[first].length
export const visits = [...orbits[shifted], orbits[shifted][0]].flatMap((a, step) => {
  const b = orbits[shifted][(step + 1) % orbits[shifted].length]
  return a.side === 0 && b.side === 1 ? [{ step, x: a.x, y: b.y }] : []
})

const gcd = (a, b) => b === 0 ? a : gcd(b, a % b)
export function coordinate(n) {
  if (n % unit === 0) return String(n / unit)
  if (n % 3 === 0) return (n / unit).toFixed(2)
  const d = gcd(n, unit)
  return `${n / d}/${unit / d}`
}
const pair = (x, y) => `(${coordinate(x)}, ${coordinate(y)})`
const display = p => pair(p.x, p.y)

const blue = 'var(--figure-blue)', orange = 'var(--figure-orange)'
const paper = 'var(--figure-paper)', ink = 'var(--figure-ink)', guide = 'var(--figure-guide)'
const draw = (values, fn) => values.map(fn).join('')
const scale = 40
const plot = ([x, y]) => [40 + scale * x, 396 - scale * y]
const point = p => plot([p.x / unit, p.y / unit])
const lens = p => [390 + 100 * scale * (p.x - 1350) / unit, 213 - 100 * scale * (p.y - 600) / unit]
const xy = ([x, y]) => `${+x.toFixed(2)} ${+y.toFixed(2)}`
const line = (a, b) => `M${xy(a)}L${xy(b)}`

function arrow([x, y], [u, v], size = 1) {
  const angle = Math.atan2(v - y, u - x) * 180 / Math.PI
  return `<path d="M-6 -5L6 0L-6 5L-3 0Z" fill="currentColor"
    transform="translate(${xy([(x + u) / 2, (y + v) / 2])}) rotate(${angle.toFixed(3)}) scale(${size})"/>`
}

function table() {
  const outline = vertices.map(p => xy(plot(p))).join(' ')
  // The grid stops at the slopes x = (y − 6)/3 and x = 12 − y.
  const vertical = [1, 2, 3, 4, 5].map(x => line(plot([x, 0]), plot([x, Math.min(9, 12 - x)])))
  const horizontal = [1, 2, 3, 4, 5, 6, 7, 8].map(y =>
    line(plot([Math.max(0, (y - 6) / 3), y]), plot([Math.min(6, 12 - y), y])))
  return `<polygon points="${outline}" fill="${blue}" fill-opacity=".046"/>
    <path d="${vertical.join('')}${horizontal.join('')}" stroke="${guide}" stroke-width="1" opacity=".58"/>
    <polygon points="${outline}" fill="none" stroke="${ink}" stroke-width="2.4"/>`
}

// Plot the two independent coordinates of an ordered pair, not a second
// physical table. The factor 100 multiplies both axes equally.
function magnifier() {
  const marks = visits.map(lens)
  return `<g text-anchor="middle" font-family="var(--serif,serif)" fill="${ink}">
    <text x="390" y="74" font-size="26"><tspan font-style="italic">(x, y)</tspan> ×100</text>
    <path d="M390 150V276 M340 213H440" stroke="${guide}" stroke-width="1.5" stroke-dasharray="4 5"/>
    <path d="M${marks.map(xy).join('L')}" stroke="${orange}" stroke-width="1.9" fill="${orange}" fill-opacity=".062"/>
    <g color="${orange}">${draw(marks.slice(1), (pt, i) => arrow(marks[i], pt))}</g>
    ${draw(marks.slice(0, -1), p => `<g transform="translate(${xy(p)})"><circle r="8" fill="${paper}"/><circle r="5.6" fill="${orange}"/></g>`)}
    <circle cx="390" cy="213" r="6.5" fill="${blue}" stroke="${paper}" stroke-width="2"/>
    <g font-size="25" fill="${orange}">
      <text x="390" y="136">7</text><text x="318" y="221">14</text>
      <text x="390" y="302">21</text><text x="471" y="221" font-size="23">0, 28</text>
    </g>
  </g>`
}

const offsets = [[0, 24], [24, 2], [18, -17], [0, -20], [-20, -8], [-21, 2]]
function construction(start, step) {
  const path = orbits[start]
  const trio = triple(path, step)
  const [a, b, c] = trio
  const side = i => plot(vertices[i % 6])
  const checkpoint = Math.floor(step / lap)
  const visited = start === first ? { x: path[0].x, y: path[1].y } : visits[checkpoint]
  const marker = lens(visited)
  const from = point(a), to = point(c)
  // Faint chords give the whole lap. The arrow shows the current construction.
  const base = Math.floor(step / lap) * lap
  const chords = draw(Array.from({ length: lap }, (_, i) => base + i), i => {
    const [p, , q] = triple(path, i)
    return line(point(p), point(q))
  })
  return `<path d="${chords}" fill="none" stroke="${blue}" stroke-width="1.8" opacity=".40"/>
    <path d="${line(side(b.side), side(b.side + 1))}" stroke="${orange}" stroke-width="5.6"/>
    <path data-hx-chord d="${line(from, to)}" stroke="${blue}" stroke-width="4" pathLength="1"/>
    <g color="${blue}">${arrow(from, to, 1.8)}</g>
    ${draw(trio, (p, i) => {
      const [dx, dy] = offsets[p.side]
      const color = i === 1 ? orange : blue
      return `<g data-hx-point="${'ABC'[i]}" transform="translate(${xy(point(p))})">
        <circle r="11" fill="${paper}"/>
        ${i === 1 ? `<rect x="-7" y="-7" width="14" height="14" fill="${color}"/>` :
          `<circle r="7" stroke="${color}" fill="${i === 0 ? paper : color}" stroke-width="3"/>`}
        <text x="${dx}" y="${dy}" font-family="var(--serif,serif)" font-size="26" font-weight="550" font-style="italic"
          fill="${color}" dominant-baseline="central" text-anchor="middle">${'ABC'[i]}</text>
      </g>`
    })}
    <circle data-hx-visit cx="${marker[0]}" cy="${marker[1]}" r="12" stroke="${start === first ? blue : orange}" stroke-width="2.8" fill="none"/>
    <text x="390" y="351" font-size="20" text-anchor="middle" fill="var(--figure-muted)"
      font-family="var(--mono,monospace)">Step ${checkpoint * lap}</text>
    <text x="390" y="386" text-anchor="middle" font-family="var(--serif,serif)" font-size="25"
      fill="${start === first ? blue : orange}">${display(visited)}</text>`
}

function description(start, step) {
  const [a, b, c] = triple(orbits[start], step)
  return `Step ${step}. A ${display(a)} on the ${sides[a.side]}, B ${display(b)} on the ${sides[b.side]}. The parallel chord from A ends at C ${display(c)} on the ${sides[c.side]}.`
}

function drawing(small = false) {
  const attr = small ? 'class="figure-thumbnail" aria-hidden="true" viewBox="0 0 600 400"' :
    `class="figure-drawing" role="img" aria-label="${description(first, 0)}" viewBox="0 0 500 440"`
  return `<svg xmlns="http://www.w3.org/2000/svg" ${attr} focusable="false">
    <g transform="${small ? 'translate(75 2) scale(.9)' : 'translate(0 0)'}">
      ${table()}${magnifier()}<g data-hx-motion>${construction(first, 0)}</g>
    </g></svg>`
}

function explanation(start, step) {
  if (step === orbits[start].length) return 'Both starting points are back in order. This is the first return.'
  if (step === 0) return start === first
    ? 'At step seven this pair returns to the center of the inset.'
    : 'A starts 0.01 farther right. Check both points after seven steps.'
  if (step === 7) return 'A is 0.01 left of its starting point and B is 1/75 higher.'
  if (step === 14) return 'B is back at its starting point. A is still 0.02 to the left.'
  if (step === 21) return 'A is 0.01 left of its start and B is 1/75 lower. One lap to go.'
  const [, b] = triple(orbits[start], step)
  const direction = ['right', 'up', 'up and left', 'left', 'down and left', 'down'][b.side]
  return `The ${sides[b.side]} through B sets the direction. From A, go ${direction} to reach C.`
}

function reading(start, step) {
  const title = ['A', 'B', 'C']
  return `<span class="figure-transcript">Step ${step} of ${orbits[start].length}. </span>
    <dl class="hexhouse-points">
      ${draw(triple(orbits[start], step), (p, i) => `<div>
        <dt><var>${title[i]}</var> ${sides[p.side]}</dt><dd>${display(p)}</dd>
      </div>`)}
    </dl>
    <p>${explanation(start, step)}</p>`
}

function controls() {
  const turn = (direction, label) => `<button type="button" aria-label="${label} step" data-hx-turn="${direction}" aria-disabled="${direction < 0}">
    <svg aria-hidden="true" focusable="false" width="22" height="16" viewBox="-11 -8 22 16">
      <path d="M-9 0H9M2 -7L9 0L2 7" transform="scale(${direction} 1)" stroke="currentColor" fill="none" stroke-width="1.6"/>
    </svg>
  </button>`
  return `<fieldset class="figure-controls hexhouse-controls" aria-label="Trace an orbit" disabled hidden>
    <div role="group" aria-label="Starting x of A">
      <span class="figure-label">Starting x of A</span>
      <div class="figure-choices">
        ${draw(Object.keys(orbits), x => `<button type="button" data-hx-start="${x}" aria-pressed="${x === first}">
          <span>${x}</span> ${orbits[x].length} steps
        </button>`)}
      </div>
    </div>
    <div class="hexhouse-position">
      <span class="figure-label">Step <span data-display="turn">0 / 7</span></span>
      <button type="button" data-hx-jump>Go to 7</button>
    </div>
    <input type="range" min="0" max="7" value="0" aria-label="Orbit step" aria-valuetext="0 of 7" style="--progress:0%">
    <div class="hexhouse-player">
      ${turn(-1, 'Previous')}
      <button type="button" class="figure-play" data-hx-play>Play</button>
      ${turn(1, 'Next')}
    </div>
  </fieldset>`
}

function workspace() {
  return `<div class="figure-workspace hexhouse-workspace">
    <div class="figure-plot">
      ${drawing()}
      <p class="hexhouse-key">The inset plots A’s base position <var>x</var> and B’s height <var>y</var> every seven steps. The ring marks the latest pair.</p>
    </div>
    <div class="figure-pane">
      ${controls()}
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${reading(first, 0)}</div>
    </div>
  </div>`
}

const comparison = `<details class="hexhouse-checks">
  <summary>Compare the exact returns</summary>
  <p>Every seven steps A lands on the base and B on the right wall. At each visit the original pair sits at the center of the inset. The shifted pair visits all four corners before it repeats.</p>
  <table class="figure-table">
    <caption class="figure-transcript">The pair of coordinates (A’s x, B’s y) every seven steps</caption>
    <thead><tr><th scope="col">Step</th><th scope="col">Start 4.50</th><th scope="col">Start 4.51</th></tr></thead>
    <tbody>${draw(visits, p => `<tr><th scope="row">${p.step}</th><td>(4.50, 2)</td><td>${display(p)}</td></tr>`)}</tbody>
  </table>
  <p>Between visits the points occupy other pairs of sides. This rules out any earlier return.</p>
</details>`

function mount(figure) {
  const find = s => figure.querySelector(s)
  const panel = find('.hexhouse-controls'), range = find('input[type="range"]')
  const diagram = find('.figure-drawing'), read = find('.figure-reading')
  const jump = find('[data-hx-jump]'), play = find('[data-hx-play]')
  const gallery = figure.closest('dialog')
  let start = first, step = 0, timer, events, observer
  const limit = () => orbits[start].length

  function setPlayLabel() {
    play.textContent = timer ? 'Pause' : step === limit() ? 'Replay' : 'Play'
    play.toggleAttribute('data-playing', Boolean(timer))
  }

  function pause() {
    clearTimeout(timer)
    timer = undefined
    observer?.disconnect()
    events?.abort()
    read.setAttribute('aria-live', 'polite')
    setPlayLabel()
  }

  function show(n, animate = true) {
    step = Math.max(0, Math.min(n, limit()))
    diagram.setAttribute('aria-label', description(start, step))
    const layer = find('[data-hx-motion]')
    layer.toggleAttribute('data-draw', animate)
    layer.innerHTML = construction(start, step)
    read.innerHTML = reading(start, step)
    for (const b of panel.querySelectorAll('[data-hx-start]')) {
      b.setAttribute('aria-pressed', b.dataset.hxStart === start)
    }
    range.max = limit()
    range.value = step
    range.setAttribute('aria-valuetext', `${step} of ${limit()}`)
    range.style.setProperty('--progress', `${100 * step / limit()}%`)
    find('[data-display="turn"]').textContent = `${step} / ${limit()}`
    jump.textContent = step === limit() ? 'Start over' : `Go to ${(Math.floor(step / lap) + 1) * lap}`
    find('[data-hx-turn="-1"]').setAttribute('aria-disabled', step === 0)
    find('[data-hx-turn="1"]').setAttribute('aria-disabled', step === limit())
    setPlayLabel()
  }

  function schedule() {
    timer = setTimeout(() => {
      if (!figure.isConnected || document.hidden || (gallery && !gallery.open)) return pause()
      if (step + 1 === limit()) pause()
      show(step + 1)
      if (step < limit()) schedule()
    }, 1650)
  }

  // On a phone the browser may center the tapped button and push the
  // drawing above the viewport. Keep it in view when both fit together.
  function reveal() {
    const plot = diagram.getBoundingClientRect()
    const controls = panel.getBoundingClientRect()
    if (controls.top < plot.bottom) return
    const top = gallery?.getBoundingClientRect().top ?? 0
    const height = gallery?.clientHeight ?? window.innerHeight
    if (controls.bottom - plot.top < height - 90 &&
      (plot.top < top + 60 || controls.bottom > top + height - 5)) {
      find('.hexhouse-workspace').scrollIntoView({ block: 'start', behavior: 'instant' })
    }
  }

  function run() {
    if (step === limit()) show(0)
    // The gallery swaps figures without closing its dialog. Listen only
    // while playing and also clean up when a page enters the back cache.
    events = new AbortController()
    const { signal } = events
    window.addEventListener('pagehide', pause, { signal })
    document.addEventListener('visibilitychange', pause, { signal })
    gallery?.addEventListener('close', pause, { signal })
    observer = new MutationObserver(() => { if (!figure.isConnected) pause() })
    observer.observe(figure.parentElement, { childList: true })
    read.setAttribute('aria-live', 'off')
    schedule()
    setPlayLabel()
  }

  range.addEventListener('input', () => {
    pause()
    show(range.valueAsNumber, false)
  })
  range.addEventListener('change', reveal)
  panel.addEventListener('click', event => {
    const button = event.target.closest('button')
    if (!button || button.matches('[aria-disabled="true"]')) return
    if (button !== play || !timer) reveal()
    if (button === play) return timer ? pause() : run()
    pause()
    if (button === jump) show(step === limit() ? 0 : (Math.floor(step / lap) + 1) * lap)
    else if (button.dataset.hxStart) {
      // Preserve the phase so the two positions at step seven can be compared.
      start = button.dataset.hxStart
      show(step > limit() ? (step - 1) % lap + 1 : step, false)
    } else show(step + Number(button.dataset.hxTurn))
  })
  panel.disabled = panel.hidden = false
}

export const hexhouse = {
  id: 'symplectic-hexhouse-octagon',
  title: 'A shift of 0.01 adds three laps',
  intro: 'Draw a line from A parallel to B’s side. Its far end is C. Replace <span class="figure-term">(A, B)</span> with <span class="figure-term">(B, C)</span> until both points return in order.',
  plate: () => drawing(true), workspace, mount,
  foot: 'With B at (6, 2), moving A from (4.50, 0) to (4.51, 0) changes the first return from 7 steps to 28. This Hexhouse illustrates an AI-reviewed preprint with no proof-assistant verification or human peer review.',
  supplement: comparison,
}
