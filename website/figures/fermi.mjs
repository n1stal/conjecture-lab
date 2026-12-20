// The reader's one-stroke example of the hypotheses on paper.tex:64–89.
// Time is measured in wall periods. Each orbit starts at x = 1/2 at phase
// zero. Only collisions with the moving wall enter the return map (β = 1,
// 0 < relative speed < 1, all moving-wall hits, paper.tex:1056–1079).
export const speeds = [0.65, 1.25, 4.1]
export const periods = 10
export const gap = phase => 1 - phase * (1 - phase)
const wallRate = phase => 2 * phase - 1
const tolerance = 1e-10

// Solve each free flight analytically, splitting it at integer times because
// the moving wall's velocity jumps there. A grazing or boundary event has
// no assigned branch. None occurs on these three finite trajectories.
export function trajectory(speed, start = 0.5) {
  if (!Number.isFinite(speed) || !Number.isFinite(start) || !(0 < start && start < 1)) throw new RangeError('Invalid launch')
  const events = []
  const hits = []
  let x = start, v = speed
  for (let period = 0; period < periods; period++) {
    let phase = 0
    while (phase < 1) {
      // gap(s+h) − (x+vh) = h² − a h + d. Only the smaller root
      // is incident. Even a particle heading left can be overtaken.
      const d = gap(phase) - x, a = v - wallRate(phase)
      const discriminant = a * a - 4 * d
      const left = v < 0 ? -x / v : Infinity
      const rest = 1 - phase
      if (a > 0 && Math.abs(discriminant) <= tolerance && a / 2 <= Math.min(left, rest))
        throw new RangeError('Grazing contact')
      const right = a > 0 && discriminant > 0 ? 2 * d / (a + Math.sqrt(discriminant)) : Infinity
      const dt = Math.min(left, right)
      if (Math.abs(dt - rest) <= tolerance) throw new RangeError('Collision at a period boundary')
      if (dt > rest) {
        x += v * rest
        break
      }
      if (!(dt > tolerance) || events.length > 1000) throw new RangeError('Unresolved flight')
      phase += dt
      const moving = dt === right
      x = moving ? gap(phase) : 0
      const wall = moving ? wallRate(phase) : 0
      // Elastic reflection reverses v − wall in the wall's rest frame.
      const after = 2 * wall - v
      const event = { time: period + phase, phase, x, moving, wall, before: v, after }
      if (moving) {
        event.relative = v - wall
        event.selected = event.relative > 0 && event.relative < 1
        hits.push(event)
      }
      events.push(event)
      v = after
    }
  }
  return { speed, start, events, hits }
}

// At an impact the marker has reached the endpoint and the displayed
// velocity is outgoing. The phase diagram always records the incoming one.
export function atTime(track, time) {
  if (!(time >= 0 && time <= periods)) throw new RangeError('Time outside the plotted interval')
  const previous = track.events.findLast(e => e.time <= time)
  const velocity = previous ? previous.after : track.speed
  const x = (previous?.x ?? track.start) + velocity * (time - (previous?.time ?? 0))
  const phase = time % 1
  const index = track.hits.findLastIndex(e => e.time <= time)
  return { time, phase, x, velocity, length: gap(phase), index }
}

// The sphere is a marker for the point particle. Its center moves between
// the two ruler ticks. Offset the engraved faces by its radius so it just
// touches them at the instant of impact.
const blue = 'var(--figure-blue)', amber = 'var(--figure-orange)'
const paper = 'var(--figure-paper)', wire = 'var(--figure-wire)', guide = 'var(--figure-guide)'
const fixed = 44, scale = 300, radius = 13
const round = n => Math.round(n * 100) / 100
const number = (n, digits = 3) => n.toFixed(digits).replace('-', '−')
const series = (length, fn) => Array.from({ length }, (_, i) => fn(i)).join('')
const path = (d, stroke = blue, width = 1, attrs = '') =>
  `<path d="${d}" stroke="${stroke}" stroke-width="${width}" fill="none" ${attrs}/>`
const label = (x, y, text, size = 18, anchor = 'middle', color = blue) =>
  `<text x="${x}" y="${y}" text-anchor="${anchor}" dominant-baseline="central" fill="${color}" font-size="${size}">${text}</text>`

function endPlate() {
  const hatch = series(25, i => `M7 ${-27 + 2.5 * i}l7 -4`)
  const screws = [-22, 22].map(y => `<circle cx="10.5" cy="${y}" r="3.3" fill="${paper}" stroke="${blue}" stroke-width="1.1"/>` +
    path(`M8 ${y + 1.8}l5 -3.6`)).join('')
  return `<path d="M1 -37H15L20 -31V31L15 37H1Z" stroke="${blue}" stroke-width="1.5" fill="${paper}"/>` +
    path('M2 -37V37M5 -37V37M16 -34V34M6 -33H16M6 33H16', blue, 1.4) +
    path(hatch, blue, .9) + screws + path('M18 -30V30', blue, 1.5)
}

function sphere() {
  // Curved hatch strokes run along parallels on the visible hemisphere.
  const strokes = series(13, i => {
    const y = -9 + i * 1.7
    const a = round(Math.sqrt(radius ** 2 - y ** 2))
    return path(`M-${a} ${round(y)}Q0 ${round(y + (radius - Math.abs(y)) * .7)} ${a} ${round(y)}`, blue, .55 + i * .095)
  })
  return `<circle r="${radius}" fill="${paper}" stroke="${blue}" stroke-width="1.45"/>
    <g transform="rotate(-36)">${strokes}</g><circle cx="-4" cy="-5" r="3.6" fill="${paper}"/>`
}

const wallX = state => round(fixed + scale * state.length)
const ballX = state => round(fixed + scale * state.x)
const direction = state => state.velocity > 0 ? 1 : -1
const vector = state => {
  const room = scale * (state.velocity > 0 ? state.length - state.x : state.x)
  const tip = round(Math.min(room + 5, 37 + 4 * Math.abs(state.velocity)))
  return tip < 27 ? '' : `M19 0H${tip}m-7 -4 7 4 -7 4`
}

function rig(state) {
  const R = wallX(state), mid = (fixed + R) / 2
  const ticks = series(41, i => `M${fixed + i * scale / 40} 112v${i % 10 === 0 ? 9 : i % 2 ? 3 : 5}`)
  return `<g stroke-linecap="round">
    <g data-width transform="translate(${mid} 16)">
      ${label(0, 0, 'ℓ = ' + number(state.length), 19)}
    </g>
    <g transform="translate(${fixed} 16) scale(${state.length} 1)" data-bracket>
      ${path('M0 9V-5M0 0H81M219 0H300M300 -5V9M8 -3L0 0 8 3M292 -3L300 0 292 3', blue, 1.25)}
    </g>
    ${path('M11 68H393M11 72H393', guide, .85)}
    ${path('M11 112H389' + ticks, wire, 1)}
    ${path('M44 31V106M269 31V106M344 31V106', guide, .95, 'stroke-dasharray="2 4"')}
    <g transform="translate(${fixed - radius} 70) scale(-1 1)">${endPlate()}</g>
    <g transform="translate(${R + radius} 70)" data-piston>
      ${endPlate()}
    </g>
    <g data-rod transform="translate(${R + radius + 20} 70) scale(${396 - R - radius - 20} 1)">
      ${path('M0 -6H1M0 -3H1M0 2H1M0 4H1M0 6H1', blue, 1.15, 'stroke-linecap="butt"')}
    </g>
    ${path('M395 54V86M398 56V84', blue, 1.6)}
    <g transform="translate(${ballX(state)} 70)" data-particle>
      ${sphere()}
      <g data-heading transform="scale(${direction(state)} 1)">${path(vector(state), blue, 2)}</g>
      <path d="M-4 36H4L0 41Z" fill="${blue}"/>
    </g>
  </g>`
}

function graph(track, state, small) {
  const left = small ? 46 : 36, right = small ? 556 : 381
  const bottom = small ? 380 : 346, top = small ? 199 : 175
  const px = phase => round(left + (right - left) * phase)
  const py = v => round(bottom - (v + 1) * (bottom - top) / 9)
  const axis = small ? '' : label(left, 147, 'Incoming velocity', 19, 'start') +
    label(right, 147, '0 &lt; u &lt; 1', 18, 'end', amber) +
    `<path d="M294 147l6 -6 6 6 -6 6Z" fill="${amber}"/>` +
    [0, .5, 1].map(s => label(px(s), 364, s, 17)).join('') +
    label((right + left) / 2, 388, 'Phase at impact', 19)
  const grid = [-1, 0, 2, 4, 6, 8].map(v =>
    path(`M${left} ${py(v)}H${right}`, v === 0 ? wire : guide, v === 0 ? 1.2 : .8) +
    (small ? '' : label(left - 9, py(v), v < 0 ? '−1' : v, 16, 'end'))).join('') +
    series(5, i => path(`M${px(i / 4)} ${top}V${bottom}`, guide, .8, i % 2 ? 'stroke-dasharray="2 4"' : ''))
  // v is signed velocity in the laboratory. At a hit with phase s the
  // wall has velocity w = 2s − 1, so 0 < u < 1 is the sloping strip.
  const strip = `M${left} ${py(-1)}L${right} ${py(1)}V${py(2)}L${left} ${py(0)}Z`
  const marks = track.hits.map((hit, i) => {
    const color = hit.selected ? amber : blue
    const r = small ? 6.5 : 4.7
    const dot = hit.selected ? `<path d="M0 -${r + 1}L${r + 1} 0 0 ${r + 1} -${r + 1} 0Z"/>` : `<circle r="${r}"/>`
    return `<g transform="translate(${px(hit.phase)} ${py(hit.before)})" data-hit="${i}" stroke="${color}" stroke-width="1.8" fill="${i <= state.index ? color : paper}">
      ${dot}<circle class="fermi-focus" r="${r + 5}" stroke-width="1.3" fill="none" visibility="${i === Math.max(0, state.index) ? 'visible' : 'hidden'}"/>
      ${small ? '' : `<circle r="10" stroke="none" fill="transparent"/>`}
    </g>`
  }).join('')
  return `<g>${axis}${grid}
    <path d="${strip}" fill="var(--figure-implied)" stroke="${amber}" stroke-width="1.1" stroke-dasharray="3 4"/>
    ${marks}
  </g>`
}

function description(track, state, playing = false) {
  const focus = Math.max(0, state.index) + 1
  const inWindow = track.hits.flatMap((e, i) => e.selected ? [i + 1] : []).join(' and ')
  const clock = playing ? 'Playback in progress.' :
    `Time ${number(state.time)}. Position ${number(state.x)}, velocity ${number(state.velocity)}. The right wall is at ${number(state.length)}.`
  return `${clock} The plot shows incoming velocity against phase. Hits ${inWindow} of ${track.hits.length} are in the window. The ring marks hit ${focus}.`
}

const initialSpeed = 1.25, initialTime = 4.5
function drawing(track, state, small = false) {
  const attr = small ? 'class="figure-thumbnail" aria-hidden="true" viewBox="0 0 600 400"' :
    `class="figure-drawing" role="img" aria-label="${description(track, state)}" viewBox="0 0 400 400"`
  return `<svg xmlns="http://www.w3.org/2000/svg" ${attr} focusable="false" font-family="var(--serif,serif)">
    <g transform="${small ? 'translate(21 0) scale(1.4)' : 'translate(0 0)'}">${rig(state)}</g>
    ${graph(track, state, small)}
  </svg>`
}

function reading(track, index) {
  const i = Math.max(0, index)
  const hit = track.hits[i]
  const motion = hit.before < 0 ? 'The wall catches the particle moving left.' :
    hit.after > 0 ? 'The particle keeps moving right after the hit.' :
    hit.wall < 0 ? 'The approaching wall speeds the particle up.' : 'The retreating wall slows the particle down.'
  return `<div class="figure-label"><span>${index < 0 ? 'Next' : 'Last'} hit · ${i + 1} of ${track.hits.length}</span><span>t = ${number(hit.time)}</span></div>
    <div class="figure-metrics">
      <div><span class="figure-label">Phase</span><strong>${number(hit.phase)}</strong></div>
      <div><span class="figure-label">Relative speed</span><strong>${number(hit.relative)}</strong></div>
    </div>
    <p><b class="${hit.selected ? 'fermi-inside' : 'figure-pass'}">${hit.selected ? 'In' : 'Outside'} the window.</b> ${motion}
      Particle velocity changes from ${number(hit.before, 2)} to ${number(hit.after, 2)}.</p>`
}

function workspace() {
  const track = trajectory(initialSpeed), state = atTime(track, initialTime)
  return `<div class="figure-workspace fermi-workspace">
    <div class="figure-plot">${drawing(track, state)}</div>
    <div class="figure-pane">
      <fieldset class="figure-controls" aria-label="Particle motion" disabled>
        <div class="figure-field" role="group" aria-label="Starting speed">
          <span class="figure-label">Starting speed</span>
          <div class="figure-choices">${speeds.map(speed =>
            `<button type="button" data-speed="${speed}" aria-pressed="${speed === initialSpeed}">${number(speed, 2)}</button>`).join('')}</div>
        </div>
        <label class="figure-field">
          <span class="figure-label"><span>Time in periods</span><span data-display="clock">${number(initialTime, 2)} / ${periods}</span></span>
          <input type="range" min="0" max="${periods}" step="any" value="${initialTime}" aria-label="Time in periods"
            aria-valuetext="${number(initialTime)} periods" style="--progress:${100 * initialTime / periods}%">
        </label>
        <div class="fermi-actions script-only">
          <button type="button" data-prev>Prev hit</button>
          <button type="button" data-play class="figure-play">Play</button>
          <button type="button" data-next>Next hit</button>
        </div>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${reading(track, state.index)}</div>
      <button type="button" class="figure-advance script-only" data-window disabled>First hit in the window</button>
    </div>
  </div>`
}

function mount(figure) {
  const find = key => figure.querySelector(key)
  const controls = find('.figure-controls'), plot = find('.figure-plot')
  const slider = find('[type="range"]'), clock = find('[data-display]')
  const prev = find('[data-prev]'), next = find('[data-next]'), play = find('[data-play]')
  const panel = find('.figure-reading'), jump = find('[data-window]')
  const reduce = matchMedia('(prefers-reduced-motion: reduce)')
  const dialog = figure.closest('dialog')
  let track = trajectory(initialSpeed), time = initialTime
  let frame, timer, observer, playing = false

  // Keep the engraved geometry. Only transforms change in free flight.
  // Refresh the phase chart once per launch and the readout once per hit.
  function bind() {
    const svg = find('.figure-drawing')
    const ball = find('[data-particle]'), piston = find('[data-piston]')
    const rod = find('[data-rod]'), arrow = find('[data-heading]'), vectorPath = arrow.firstElementChild
    const width = find('[data-width]'), bracket = find('[data-bracket]')
    const markers = [...plot.querySelectorAll('[data-hit]')]
    let shown
    return state => {
      const x = wallX(state)
      ball.setAttribute('transform', `translate(${ballX(state)} 70)`)
      piston.setAttribute('transform', `translate(${x + radius} 70)`)
      rod.setAttribute('transform', `translate(${x + radius + 20} 70) scale(${396 - x - radius - 20} 1)`)
      arrow.setAttribute('transform', `scale(${direction(state)} 1)`)
      vectorPath.setAttribute('d', vector(state))
      bracket.setAttribute('transform', `translate(${fixed} 16) scale(${state.length} 1)`)
      width.setAttribute('transform', `translate(${(fixed + x) / 2} 16)`)
      setText(width.firstElementChild, 'ℓ = ' + number(state.length))
      svg.setAttribute('aria-label', description(track, state, playing))
      if (shown === state.index) return
      shown = state.index
      markers.forEach((g, i) => {
        g.setAttribute('fill', i <= shown ? g.getAttribute('stroke') : paper)
        g.querySelector('.fermi-focus').setAttribute('visibility', i === Math.max(0, shown) ? 'visible' : 'hidden')
      })
      panel.innerHTML = reading(track, shown)
      setText(jump, visit().label)
    }
  }

  function setText(element, label) {
    if (element.textContent !== label) element.textContent = label
  }

  function visit() {
    const first = track.hits.find(hit => hit.selected)
    const target = track.hits.find(hit => hit.selected && hit.time > time) ?? first
    return { time: target.time, label: target === first ? 'First hit in the window' : 'Next hit in the window' }
  }

  let update = bind()
  function render(t) {
    time = Math.max(0, Math.min(periods, t))
    const state = atTime(track, time)
    update(state)
    slider.value = time
    slider.setAttribute('aria-valuetext', number(time) + ' periods')
    slider.style.setProperty('--progress', 100 * time / periods + '%')
    setText(clock, number(time, 2) + ' / ' + periods)
    prev.disabled = time === 0
    next.disabled = time === periods
    const previous = track.hits[0].time < time
    const following = track.hits[state.index + 1]
    setText(prev, previous ? 'Prev hit' : 'Start')
    setText(next, following ? 'Next hit' : 'End')
    setText(play, playing ? 'Pause' : time === periods ? 'Replay' : 'Play')
    play.toggleAttribute('data-playing', playing)
  }

  function pause() {
    if (!playing) return
    playing = false
    cancelAnimationFrame(frame)
    clearTimeout(timer)
    observer?.disconnect()
    document.removeEventListener('visibilitychange', pause)
    window.removeEventListener('pagehide', pause)
    dialog?.removeEventListener('close', pause)
    reduce.removeEventListener('change', pause)
    panel.setAttribute('aria-live', 'polite')
    render(time)
  }

  function seek(t) {
    pause()
    render(t)
  }

  function start() {
    if (time === periods) render(0)
    playing = true
    panel.setAttribute('aria-live', 'off')
    render(time)
    document.addEventListener('visibilitychange', pause)
    window.addEventListener('pagehide', pause)
    dialog?.addEventListener('close', pause)
    reduce.addEventListener('change', pause)
    if ('IntersectionObserver' in window) {
      observer = new IntersectionObserver(([entry]) => { if (!entry.isIntersecting) pause() })
      observer.observe(plot)
    }
    let previous = performance.now()
    function advance(now = performance.now()) {
      if (!playing || !figure.isConnected || document.hidden || (dialog && !dialog.open)) return pause()
      // One period takes two seconds. With reduced motion visit the
      // discrete return section instead of animating the intervening flights.
      const t = reduce.matches ? track.hits.find(hit => hit.time > time)?.time ?? periods :
        time + Math.max(0, now - previous) / 2000
      previous = now
      if (t >= periods) return seek(periods)
      render(t)
      schedule()
    }
    function schedule() {
      if (reduce.matches) timer = setTimeout(advance, 1100)
      else frame = requestAnimationFrame(advance)
    }
    schedule()
  }

  slider.addEventListener('input', () => seek(slider.valueAsNumber))
  jump.addEventListener('click', () => seek(visit().time))
  prev.addEventListener('click', () => seek(track.hits.findLast(hit => hit.time < time)?.time ?? 0))
  next.addEventListener('click', () => seek(track.hits.find(hit => hit.time > time)?.time ?? periods))
  play.addEventListener('click', () => playing ? pause() : start())
  plot.addEventListener('click', ({ target }) => {
    const marker = target.closest('[data-hit]')
    if (marker) seek(track.hits[marker.dataset.hit].time)
  })
  const buttons = [...controls.querySelectorAll('[data-speed]')]
  for (const button of buttons) button.addEventListener('click', () => {
    pause()
    const speed = Number(button.dataset.speed)
    if (speed === track.speed) return
    for (const b of buttons) b.setAttribute('aria-pressed', b === button)
    track = trajectory(speed)
    plot.innerHTML = drawing(track, atTime(track, 0))
    update = bind()
    render(0)
  })
  jump.disabled = false
  controls.disabled = false
  render(time)
}

export const fermi = {
  id: 'fermi-ulam-bernoulli-returns',
  title: 'A particle between two walls',
  intro: 'The particle starts halfway across a unit gap, moving right. The right wall slides in and out ten times. Each mark is one hit on that wall. Filled marks have already happened.',
  plate() {
    const track = trajectory(initialSpeed)
    return drawing(track, atTime(track, initialTime), true)
  },
  workspace, mount,
  foot: 'At phase <var>s</var> the gap is <span class="figure-term">ℓ = 1 − s + s²</span>. Diamonds mark hits with relative speed <var>u</var> between 0 and 1. The ring identifies the hit shown. Measurements are rounded. This finite example illustrates the return rule in an AI-reviewed preprint with no formal verification or human peer review.',
  supplement: `<details class="fermi-note">
    <summary>How is a collision calculated?</summary>
    <p>Rightward velocities are positive. Phase <var>s</var> is time since the period began. At phase <var>s</var> the sliding wall moves at <span class="figure-term">w = 2s − 1</span>. If the particle arrives at velocity <var>v</var>, it approaches the wall at <span class="figure-term">u = v − w</span> and leaves at velocity <span class="figure-term">2w − v</span>. The fixed wall just reverses the velocity.</p>
    <p>For example, starting at speed 0.65 gives a first hit at phase 0.4. The wall moves at −0.2, so the relative speed is 0.85 and the outgoing velocity is −1.05. None of the three runs grazes the wall or hits it at a restart.</p>
    <p>Playback slows the motion to two seconds per period. With reduced motion, it steps through individual hits. A finite list of speeds cannot establish the paper’s statistical conclusions.</p>
  </details>`,
}
