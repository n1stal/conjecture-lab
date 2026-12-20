// A, B, C and D occupy the low four bits. D needs all the other tasks.
// Enumerate the ideals and their cover relations directly from that rule.
const tasks = ['A', 'B', 'C', 'D']
const members = mask => tasks.filter((_, i) => mask & (1 << i))
const name = mask => members(mask).join('') || '∅'
export const ideals = Array.from({ length: 16 }, (_, i) => i)
  .filter(mask => !(mask & 8) || (mask & 7) === 7)
  .sort((a, b) => members(a).length - members(b).length)
export const frequencies = tasks.map((_, i) => ideals.filter(m => m & (1 << i)).length)
export const covers = ideals.flatMap(m => ideals
  .filter(n => (m & n) === m && members(n).length === members(m).length + 1)
  .map(n => [m, n]))

// The factor 3q + q^(-7) - 4 increases strictly on [1.27, 4/3].
// This brackets the nontrivial root, away from the excluded equality at 1.
function crossing() {
  let lo = 1.27, hi = 4 / 3
  for (let i = 0; i < 50; i++) {
    const q = (lo + hi) / 2
    if (3 * q + q ** -7 < 4) lo = q
    else hi = q
  }
  return ((lo + hi) / 2) ** 2
}

export const threshold = crossing()
// Give the symbolic equality its own keyboard stop, between 1.61 and 1.62.
// No rounded decimal or tolerance interval is classified as equality.
export const bases = [...Array.from({ length: 100 }, (_, i) => (101 + i) / 100), threshold]
  .sort((a, b) => a - b)
const atThreshold = bases.indexOf(threshold)
export function compare(c) {
  const mean = frequencies.reduce((s, u) => s + c ** u, 0) / tasks.length
  const target = c ** (ideals.length / 2)
  const percent = c === threshold ? 0 : 100 * (mean / target - 1)
  return { mean, target, percent }
}

const blue = 'var(--figure-blue)', copper = 'var(--figure-orange)'
const paper = 'var(--figure-paper)', ink = 'var(--figure-ink)'
const round = x => Math.round(x * 100) / 100
const draw = (items, f) => items.map(f).join('')

// Orthographic projection with the vertical coordinate assigned to A.
// The back corner BC stays clear of A even at the smallest phone width.
const yaw = 31 * Math.PI / 180, pitch = 21 * Math.PI / 180
const side = 186
function project(m) {
  if (m === 15) return [project(7)[0], 28]
  const [a, b, c] = [1, 2, 4].map(bit => m & bit ? side / 2 : -side / 2)
  const x = c * Math.sin(yaw) - b * Math.cos(yaw)
  const z = b * Math.sin(yaw) + c * Math.cos(yaw)
  return [round(200 + x), round(232 - a * Math.cos(pitch) - z * Math.sin(pitch))]
}

const offsets = {
  0: [34, 3], 1: [29, 28], 2: [-32, 0], 4: [32, 0],
  3: [-39, 0], 5: [39, 0], 6: [-30, -32], 7: [-51, -14], 15: [66, 0],
}
const faces = [[0, 1, 3, 2], [0, 4, 5, 1], [1, 3, 7, 5]]
const filters = [[1, 3, 7, 5], [2, 3, 7, 6], [4, 5, 7, 6]]
const polygon = vertices => 'M' + vertices.map(i => project(i).join(' ')).join('L') + 'Z'
const nextSteps = mask => covers.filter(([m]) => m === mask)

function arrow([m, n]) {
  const [a, b] = project(m), [x, y] = project(n)
  const angle = round(Math.atan2(y - b, x - a) * 180 / Math.PI)
  return `<path d="M-32 -6L-18 0L-32 6L-29 0Z" fill="${n === 15 ? copper : blue}"
    transform="translate(${x} ${y}) rotate(${angle})"/>`
}

// Fine parallel rulings follow actual edges of the selected face.
function ruling([a, b, c, d], count) {
  function between(i, j, t) {
    const end = project(j)
    return project(i).map((v, k) => round(v + (end[k] - v) * t)).join(' ')
  }
  return Array.from({ length: count - 1 }, (_, i) => {
    const t = (i + 1) / count
    return `M${between(a, b, t)}L${between(d, c, t)}`
  }).join('')
}

function cube(small = false) {
  const walls = draw(faces, (face, i) => `<path d="${polygon(face)}" fill="${blue}" fill-opacity="${[.045, .095, .06][i]}"/>`)
  const planes = draw(filters, (face, i) => `<g data-plane="${i}" opacity="${i ? 0 : 1}">
    <path d="${polygon(face)}" fill="${blue}" fill-opacity=".12"/>
    <path d="${ruling(face, small ? 19 : 26)}" stroke="${blue}" stroke-width="1" stroke-opacity=".62"/>
  </g>`)
  const edges = draw(covers, ([a, b]) => {
    const front = a !== 6 && b !== 6
    return `<path d="M${project(a).join(' ')}L${project(b).join(' ')}" data-edge="${a} ${b}"
      stroke="${b === 15 ? copper : a & b & 1 ? blue : 'var(--figure-wire)'}"
      stroke-width="${b === 15 || (a & b & 1) ? 2.8 : 1.8}"${front ? '' : ' stroke-dasharray="5 5"'}/>`
  })
  const pins = draw(ideals, m => {
    const [dx, dy] = offsets[m]
    const lit = Boolean(m & 1)
    const color = m === 15 ? copper : blue
    const radius = small ? 11 : 9
    return `<g transform="translate(${project(m).join(' ')})" data-pin="${m}" style="color:${color}">
      <circle r="${radius + 6}" fill="none" stroke="currentColor" stroke-width="1.5" opacity="${lit ? 1 : 0}"/>
      <circle r="${radius + 2}" fill="${paper}"/>
      <circle class="duffus-core" r="${radius}" fill="${lit ? color : paper}" stroke="currentColor" stroke-width="2.3"/>
      <text x="${dx}" y="${dy + 1}" text-anchor="middle" dominant-baseline="central"
        font-family="var(--serif)" font-size="${small ? 27 : 24}" font-weight="510"
        paint-order="stroke" stroke="${paper}" stroke-width="4" fill="${lit ? color : ink}">${name(m)}</text>
    </g>`
  })
  const shape = walls + planes + edges + '<g data-arrows></g>' + pins
  return small ? `<svg aria-hidden="true" focusable="false" class="figure-thumbnail" viewBox="0 0 600 400" preserveAspectRatio="xMidYMid slice">
    <g transform="translate(100)">${shape}</g></svg>` :
    `<svg class="figure-drawing" viewBox="0 0 400 400" role="img" focusable="false"
      aria-label="The cube has corners ∅, A, B, C, AB, AC, BC and ABC. An extra edge joins ABC to ABCD.">${shape}</svg>`
}

function vertex(m, i) {
  const [x, y] = project(m), [dx, dy] = offsets[m]
  // One hit area covers both the pin and its typeset name, including ABCD.
  const half = 6 + 9 * name(m).length
  const left = Math.min(-18, dx - half), right = Math.max(18, dx + half)
  return `<button type="button" class="duffus-pick" data-ideal="${m}" role="radio" aria-checked="false"
    aria-label="${m ? name(m) : 'Empty selection'}" tabindex="${i ? -1 : 0}"
    style="left:${(x + (left + right) / 2) / 4}%;top:${(y + dy / 2) / 4}%;
      width:max(44px, ${(right - left) / 4}%);height:max(44px, ${(Math.abs(dy) + 36) / 4}%)"></button>`
}

function selectionNote(task, mask) {
  if (task === 3) return 'Only ABCD contains D. Its contribution to the sum is c.'
  if (task !== null) return `${tasks[task]} appears at four corners and in ABCD. Its contribution to the sum is c⁵.`
  const next = nextSteps(mask).map(([m, n]) => name(n - m))
  const detail = mask === 15 ? 'All four tasks are included.' :
    mask === 7 ? 'Now you can add D.' :
      `You can add ${new Intl.ListFormat('en', { type: 'disjunction' }).format(next)}.`
  return `${mask ? name(mask) : 'Empty selection'} · ${ideals.indexOf(mask) + 1} of 9. ${detail}`
}

const X = c => round(54 + 290 * (c - 1))
const Y = p => round(116 - 10.5 * p)
const point = c => [X(c), Y(compare(c).percent)].join(' ')
const drop = c => `M${point(c)}V200`
function curve() {
  const arc = (a, b, color) => {
    const d = 'M' + Array.from({ length: 65 }, (_, i) => point(a + (b - a) * i / 64)).join('L')
    return `<path d="${d}V116Z" fill="${color}" fill-opacity=".11"/>
      <path d="${d}" fill="none" stroke="${color}" stroke-width="2.7"/>`
  }
  return `<svg class="duffus-curve" viewBox="0 0 360 244" role="img" focusable="false"
    aria-label="Difference from target as a percentage of the target. For bases above 1 it starts below zero, crosses at about 1.615918 and stays positive.">
    <g font-family="var(--mono)" font-size="16" fill="var(--figure-muted)">
      ${draw([-4, 0, 4, 8], p => `<path d="M54 ${Y(p)}H344" stroke="var(--figure-${p ? 'line' : 'wire'})" stroke-width="${p ? 1 : 1.5}"/>
        <text x="39" y="${Y(p) + 5}" text-anchor="end">${p < 0 ? '−' : p > 0 ? '+' : ''}${Math.abs(p)}%</text>`)}
      ${draw([1, 1.25, 1.5, 1.75, 2], c => `<path d="M${X(c)} 206v7" stroke="var(--figure-wire)"/>
        <text x="${X(c)}" y="235" text-anchor="middle">${c}</text>`)}
    </g>
    <path d="M${X(threshold)} 28V200" stroke="${ink}" stroke-dasharray="3 4"/>
    <text x="${X(threshold)}" y="18" fill="${ink}" text-anchor="middle" font-family="var(--serif)" font-size="23" font-style="italic">c*</text>
    ${arc(1, threshold, copper)}${arc(threshold, 2, blue)}
    <circle cx="54" cy="116" r="4.3" stroke="${copper}" fill="${paper}" stroke-width="2"/>
    <circle cx="${X(threshold)}" cy="116" r="4" fill="${ink}"/>
    <path data-drop d="${drop(threshold)}" stroke="none" stroke-opacity=".65"/>
    <g data-probe transform="translate(${point(threshold)})" style="color:${ink}">
      <circle r="11" fill="currentColor" fill-opacity=".15"/>
      <circle r="6.5" fill="currentColor" stroke="${paper}" stroke-width="2"/>
    </g>
  </svg>`
}

function reading(c) {
  const { mean, target, percent } = compare(c)
  const atRoot = c === threshold
  const metric = (title, value) => `<div><span class="figure-label">${title}</span><strong>${value.toFixed(3)}</strong></div>`
  const verdict = atRoot ? 'Equal at the threshold.' :
    `The mean is ${Math.abs(percent).toFixed(2)}% ${percent < 0 ? 'below' : 'above'} target.`
  return `<div class="figure-metrics">${metric('Mean', mean)}${metric('Target', target)}</div>
    <p><strong class="${percent < 0 ? 'figure-miss' : 'figure-pass'}">${verdict}</strong></p>`
}

const display = c => c === threshold ? `≈ ${c.toFixed(6)}` : c.toFixed(2)
const spoken = c => c === threshold ? `Threshold, approximately ${c.toFixed(6)}` : c.toFixed(2)
const progress = i => `${100 * i / (bases.length - 1)}%`

function workspace() {
  return `<div class="figure-workspace duffus">
    <fieldset class="figure-controls" aria-label="The nine valid selections" disabled>
      <div class="figure-plot">
        ${cube()}
        <div role="radiogroup" aria-label="Inspect a selection">${draw(ideals, vertex)}</div>
      </div>
      <div class="figure-field" role="group" aria-label="Show selections containing a task">
        <span class="figure-label">Selections per task</span>
        <div class="figure-choices duffus-counts">${draw(tasks, (t, i) =>
          `<button type="button" data-task="${i}" aria-pressed="${i === 0}">
            ${t} <span>${frequencies[i]}</span></button>`)}</div>
      </div>
      <p class="duffus-note" aria-live="polite" aria-atomic="true">${selectionNote(0)}</p>
    </fieldset>
    <div class="figure-pane">
      <fieldset class="figure-controls" aria-label="Compare the mean with the target" disabled>
        <span class="figure-label">Mean above or below target</span>
        <div class="duffus-rail">
          ${curve()}
          <input type="range" min="0" max="${bases.length - 1}" value="${atThreshold}" aria-label="Base c"
            aria-valuetext="${spoken(threshold)}" style="--progress:${progress(atThreshold)}">
        </div>
        <div class="figure-field">
          <span class="figure-label"><span>Base <var>c</var></span><span data-display="base">${display(threshold)}</span></span>
        </div>
        <div class="figure-choices" role="group" aria-label="Example bases">
          ${draw([1.25, threshold, 2], c => `<button type="button" data-base="${bases.indexOf(c)}"
            aria-pressed="${c === threshold}">${c === threshold ? 'Threshold' : display(c)}</button>`)}
        </div>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${reading(threshold)}</div>
    </div>
  </div>`
}

function mount(figure) {
  const all = selector => [...figure.querySelectorAll(selector)]
  const radios = all('[data-ideal]')
  const slider = figure.querySelector('input[type="range"]')
  const probe = figure.querySelector('[data-probe]')
  const graph = figure.querySelector('.duffus-curve')
  const guide = figure.querySelector('[data-drop]')

  function highlight(task, mask) {
    const lit = m => task === null ? m === mask : Boolean(m & (1 << task))
    figure.querySelector('[data-arrows]').innerHTML = draw(nextSteps(mask), arrow)
    for (const [i, plane] of all('[data-plane]').entries()) {
      plane.setAttribute('opacity', i === task ? '1' : '0')
    }
    for (const edge of all('[data-edge]')) {
      const [a, b] = edge.dataset.edge.split(' ').map(Number)
      const active = task === null ? a === mask : lit(a) && lit(b)
      edge.setAttribute('stroke', b === 15 ? copper : active ? blue : 'var(--figure-wire)')
      edge.setAttribute('stroke-width', active || b === 15 ? '2.8' : '1.8')
    }
    for (const pin of all('[data-pin]')) {
      const active = lit(Number(pin.dataset.pin))
      pin.firstElementChild.setAttribute('opacity', active ? '1' : '0')
      pin.querySelector('.duffus-core').setAttribute('fill', active ? 'currentColor' : paper)
      pin.lastElementChild.setAttribute('fill', active ? 'currentColor' : ink)
    }
    radios.forEach((radio, i) => {
      radio.setAttribute('aria-checked', ideals[i] === mask)
      radio.tabIndex = ideals[i] === (mask ?? 0) ? 0 : -1
    })
    for (const button of all('[data-task]')) {
      const i = Number(button.dataset.task)
      button.setAttribute('aria-pressed', i === task)
      button.toggleAttribute('data-included', Boolean(mask & (1 << i)))
    }
    figure.querySelector('.duffus-note').textContent = selectionNote(task, mask)
  }

  function adjust(i) {
    const c = bases[i]
    slider.value = i
    slider.setAttribute('aria-valuetext', spoken(c))
    slider.style.setProperty('--progress', progress(i))
    figure.querySelector('[data-display]').textContent = display(c)
    probe.setAttribute('transform', `translate(${point(c)})`)
    probe.style.color = c === threshold ? ink : c < threshold ? copper : blue
    guide.setAttribute('stroke', c === threshold ? 'none' : probe.style.color)
    guide.setAttribute('d', drop(c))
    for (const button of all('[data-base]')) button.setAttribute('aria-pressed', Number(button.dataset.base) === i)
    figure.querySelector('.figure-reading').innerHTML = reading(c)
  }

  for (const [i, radio] of radios.entries()) {
    const pin = figure.querySelector(`[data-pin="${ideals[i]}"]`)
    radio.addEventListener('pointerenter', () => pin.setAttribute('data-hover', ''))
    radio.addEventListener('pointerleave', () => pin.removeAttribute('data-hover'))
    radio.addEventListener('click', () => highlight(null, ideals[i]))
    radio.addEventListener('keydown', event => {
      const next = { ArrowRight: i + 1, ArrowDown: i + 1, ArrowLeft: i - 1, ArrowUp: i - 1,
        Home: 0, End: radios.length - 1 }[event.key]
      if (next === undefined) return
      event.preventDefault()
      const j = (next + radios.length) % radios.length
      highlight(null, ideals[j])
      radios[j].focus()
    })
  }
  for (const b of all('[data-task]')) b.addEventListener('click', () => highlight(Number(b.dataset.task), null))
  for (const b of all('[data-base]')) b.addEventListener('click', () => adjust(Number(b.dataset.base)))
  slider.addEventListener('input', () => adjust(slider.valueAsNumber))
  // A tap or horizontal drag selects the same stops as the keyboard.
  function scrub(event) {
    const { left, width } = graph.getBoundingClientRect()
    const x = (event.clientX - left) * 360 / width
    const nearest = bases.reduce((j, c, i) => Math.abs(X(c) - x) < Math.abs(X(bases[j]) - x) ? i : j, 0)
    if (nearest !== slider.valueAsNumber) adjust(nearest)
  }
  let touch
  graph.addEventListener('pointerdown', event => {
    if (!event.isPrimary || event.button !== 0) return
    graph.setPointerCapture(event.pointerId)
    touch = event.pointerType === 'touch' ? event : null
    if (!touch) scrub(event)
  })
  graph.addEventListener('pointermove', event => {
    if (!graph.hasPointerCapture(event.pointerId)) return
    // Let a vertical swipe scroll the page without changing the base.
    if (touch && Math.abs(event.clientX - touch.clientX) < Math.max(5, Math.abs(event.clientY - touch.clientY))) return
    touch = null
    scrub(event)
  })
  graph.addEventListener('pointerup', event => {
    if (graph.hasPointerCapture(event.pointerId)) scrub(event)
  })
  for (const fieldset of all('fieldset')) fieldset.disabled = false
}

export const duffus = {
  id: 'duffus-sands-1999',
  title: 'The ninth selection',
  intro: 'The eight corners represent all subsets of A, B and C. D requires all three. <span class="script-only">Pick a vertex to see what you can add, or a task to find every selection that contains it.</span>',
  workspace, mount, plate: () => cube(true),
  foot: 'In Duffus and Sands’s example the mean <span class="figure-term">(3c⁵ + c)/4</span> falls short of the target <span class="figure-term">c<sup>9/2</sup></span> for <span class="figure-term">1 &lt; c &lt; c*</span>. They meet at <span class="figure-term">c* ≈ 1.615918</span>. The paper proves that every base at or above this threshold works for all finite distributive lattices.',
}
