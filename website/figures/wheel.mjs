// The pentagonal wheel construction in the proof of v(W₅) = 17.
// A–E run clockwise from the top. Set numbers are local to this figure.
const rim = 'ABCDE'
const nodes = 'H' + rim
const sides = ['AB', 'BC', 'CD', 'DE', 'EA']
const edges = [...rim].map(v => 'H' + v).concat(sides)
export const wheelSets = Object.freeze([
  'HABC', 'HABD', 'HABE', 'HACD', 'HACE', 'HADE', 'HBCD', 'HBCE', 'HBDE', 'HCDE',
  'HABCD', 'HABCE', 'HABDE', 'HACDE', 'HBCDE', 'HABCDE', rim,
])

export function compareWheel(first, second) {
  const vertices = [...first].filter(v => second.includes(v))
  const shared = edges.filter(([u, v]) => vertices.includes(u) && vertices.includes(v))
  return { vertices, shared }
}

// The initial pair shares just C–D. Keeping the same first set and
// replacing the rim with HABE gives the contrasting single spoke H–A.
const opening = ['HACD', rim]
const initial = compareWheel(...opening)
const blue = 'var(--figure-blue)', copper = 'var(--figure-orange)'
const paper = 'var(--figure-paper)', wire = 'var(--figure-wire)'
const each = (items, render) => [...items].map(render).join('')
const edgeName = edge => edge[0] + '–' + edge[1]
const label = edge => (edge[0] === 'H' ? 'Spoke ' : 'Rim edge ') + edgeName(edge)
const round = n => Math.round(n * 100) / 100
const polar = (i, radius) => {
  const a = i * 2 * Math.PI / 5
  return [round(200 + radius * Math.sin(a)), round(200 - radius * Math.cos(a))]
}
const radius = 145
const point = v => polar(rim.indexOf(v), v === 'H' ? 0 : radius)
const join = ([a, b]) => 'M' + point(a).join(' ') + 'L' + point(b).join(' ')

// Rule the circular segments between the five straight sides and the
// compass circle. The rulings stop outside the graph, never across a face.
function segment(count) {
  const inset = radius * Math.cos(Math.PI / 5)
  return Array.from({ length: count }, (_, i) => {
    const y = inset + (radius - inset) * (i + 1) / (count + 1)
    const x = round(Math.sqrt(radius ** 2 - y ** 2))
    return 'M-' + x + ' -' + round(y) + 'H' + x
  }).join('')
}

function engraving(mark, small) {
  const hatch = segment(small ? 8 : 12)
  const ticks = Array.from({ length: 60 }, (_, i) => {
    const a = polar(i / 12, 179), b = polar(i / 12, i % 6 === 0 ? 190 : 183)
    return 'M' + a.join(' ') + 'L' + b.join(' ')
  }).join('')
  return `<g fill="none" stroke="${blue}">
    <circle cx="200" cy="200" r="177" stroke-width="1" opacity=".42"/>
    <path d="${ticks}" stroke-width="1.25" opacity=".56"/>
    <circle cx="200" cy="200" r="${radius}" stroke-width="1.3" opacity=".5"/>
    ${each(sides, (e, i) => `<path transform="translate(200 200) rotate(${36 + i * 72})"
      d="${hatch}" stroke="${e === mark ? copper : blue}" stroke-width="1.1" opacity="${e === mark ? .8 : .34}"/>`)}
  </g>`
}

function drawing({ vertices, shared }, index = 0, small = false) {
  const mark = shared[index]
  const links = each(edges, e => `<path data-wheel-edge="${e}" d="${join(e)}"
    stroke="${shared.includes(e) ? blue : wire}" stroke-width="${shared.includes(e) ? 2.8 : 1.8}"
    opacity="${shared.includes(e) ? 1 : .92}"/>`)
  const trace = `<g data-wheel-mark="${mark}" fill="none">
    <path stroke="${paper}" stroke-width="13" d="${join(mark)}"/>
    <path class="wheel-trace" pathLength="100" stroke="${copper}" stroke-width="${small ? 10 : 8}" d="${join(mark)}"/>
    <path stroke="${paper}" stroke-width="1.5" d="${join(mark)}"/>
  </g>`
  const pins = each(nodes, v => {
    const common = vertices.includes(v)
    const r = small ? 24 : 21
    return `<g transform="translate(${point(v).join(' ')})" data-wheel-node="${v}"${common ? ' data-wheel-common' : ''}>
      <circle r="${r + 6}" fill="${paper}"/>
      ${mark.includes(v) ? `<circle r="${r + 5}" stroke="${copper}" stroke-width="2.5" fill="none"/>` : ''}
      <circle r="${r}" fill="${common ? blue : paper}" stroke="${common ? blue : wire}" stroke-width="2"/>
      <text y="2" text-anchor="middle" dominant-baseline="central" font-family="var(--serif,serif)"
        font-size="${small ? 31 : 26}" font-weight="510" fill="${common ? paper : 'var(--figure-ink)'}">${v}</text>
    </g>`
  })
  // A larger pointer target follows each shared edge exactly. The next
  // button under the drawing gives keyboard access to the same choices.
  const hits = shared.length > 1 ? each(shared, e =>
    `<path data-wheel-hit="${e}" d="${join(e)}" stroke="transparent" stroke-width="36"/>`) : ''
  const image = engraving(mark, small) + links + trace + hits + pins
  return small ? `<svg aria-hidden="true" focusable="false" class="figure-thumbnail" viewBox="0 0 600 400" preserveAspectRatio="xMidYMid slice">
    <g transform="translate(100)">${image}</g></svg>` :
    `<svg class="figure-drawing" viewBox="0 0 400 400" role="img" focusable="false"
      aria-label="Pentagon A, B, C, D, E with hub H. Shared vertices ${vertices.join(', ')}. ${label(mark)} is marked.">${image}</svg>`
}

// The small wheels use rounded coordinates to keep the printed register
// compact. Each closed round cap is one vertex, in the same order as above.
const mini = Object.fromEntries([...nodes].map(v => [v, point(v).map(n => Math.round(n / 8)).join(' ')]))
function specimen(set) {
  const links = items => each(items, ([a, b]) => 'M' + mini[a] + 'L' + mini[b])
  const pins = items => each(items, v => 'M' + mini[v] + 'h0')
  const included = edges.filter(([a, b]) => set.includes(a) && set.includes(b))
  return `<svg viewBox="1 1 48 48" aria-hidden="true" focusable="false" stroke-linecap="round">
    <path d="${links(edges)}" stroke="var(--figure-line)"/>
    <path d="${links(included)}" stroke="${blue}" stroke-width="1.5"/>
    <path d="${pins(nodes)}" stroke="${wire}" stroke-width="7.5"/>
    <path d="${pins(nodes)}" stroke="${paper}" stroke-width="5.5"/>
    <path d="${pins(set)}" stroke="${blue}" stroke-width="8"/>
  </svg>`
}

function register() {
  const groups = [
    ['Hub and three corners', wheelSets.slice(0, 10)],
    ['Hub and four corners', wheelSets.slice(10, 15)],
    ['Hub and five corners', wheelSets.slice(15, 16)],
    ['Five corners alone', wheelSets.slice(16)],
  ]
  return `<details class="wheel-register">
    <summary>Count the 17 sets</summary>
    <p>To keep three corners, choose the two to leave out. There are ten such pairs. To keep four, leave out just one.</p>
    ${each(groups, ([name, sets]) => `<div class="wheel-group">
      <div class="wheel-rule"><span>${name}</span><strong>${sets.length}</strong></div>
      <ul role="list">${each(sets, set => `<li>${specimen(set)}<span>${set}</span></li>`)}</ul>
    </div>`)}
    <p>The 10 + 5 + 1 sets with H give 120 pairs. Adding the rim gives 16 more pairs. All 136 pairs share at least one edge.</p>
  </details>`
}

function selector(value, i) {
  const words = i ? 'Second set' : 'First set'
  return `<label class="wheel-choice">
    <span class="wheel-specimen">${specimen(value)}</span>
    <span class="figure-label">${words}</span>
    <select aria-label="${words}" autocomplete="off">
      ${each(wheelSets, (set, j) => `<option value="${set}"${value === set ? ' selected' : ''}${opening[1 - i] === set ? ' disabled' : ''}>${j + 1} · ${[...set].join(' ')}</option>`)}
    </select>
  </label>`
}

function explain({ vertices, shared }) {
  const count = vertices.length
  if (vertices.includes('H')) {
    if (count === 2) return `The only common corner is ${vertices[1]}. Both sets also contain H. Together these two vertices give the only shared edge.`
    const rimCount = shared.length - count + 1
    return `Each of the ${count - 1} common corners forms a spoke with H.` +
      (rimCount ? ` The sets also share ${rimCount === 1 ? 'one rim edge' : rimCount + ' rim edges'}.` :
        ' The corners are apart, so there is no shared rim edge.')
  }
  if (count === 5) return 'These sets differ only at the hub. Every side of the pentagon belongs to both.'
  if (count === 4) {
    const missing = [...rim].find(v => !vertices.includes(v))
    return `Leaving out ${missing} breaks the rim into a chain of three edges. All three belong to both sets.`
  }
  if (shared.length === 2) return 'These three corners are consecutive on the rim. They give two shared edges, one on each side of the middle corner.'
  const [a, b] = shared[0]
  const alone = vertices.find(v => v !== a && v !== b)
  return `${alone} belongs to both sets. Neither of its neighbors does, so ${a}–${b} is the only shared edge.`
}

const switchLabel = pair => pair.includes(rim) ? 'Compare two hub sets' : 'Bring in set 17'
function workspace() {
  return `<div class="figure-workspace wheel-space">
    <div class="figure-plot">${drawing(initial)}</div>
    <div class="figure-pane">
      <fieldset class="figure-controls" aria-label="Choose two different sets" disabled>
        ${each(opening, selector)}
        <button type="button" class="wheel-switch script-only">${switchLabel(opening)}</button>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">
        <span class="figure-label">In both sets <span class="wheel-letters">${initial.vertices.join(' ')}</span></span>
        <div class="wheel-evidence">
          <strong class="figure-equation">${label(initial.shared[0])}</strong>
          <button type="button" hidden class="wheel-next script-only">
            <span class="figure-transcript">Next shared edge. Showing </span><span class="wheel-index"></span>
          </button>
        </div>
        <p>${explain(initial)}</p>
      </div>
    </div>
  </div>
  ${register()}`
}

function mount(figure) {
  const plot = figure.querySelector('.figure-plot')
  const controls = figure.querySelector('.figure-controls')
  const selects = [...controls.querySelectorAll('select')]
  const specimens = controls.querySelectorAll('.wheel-specimen')
  const swap = controls.querySelector('.wheel-switch')
  const next = figure.querySelector('.wheel-next')
  const pair = [...opening]
  const saved = [opening[0], 'HABE']
  let match = initial
  let index = 0

  function markEdge(i) {
    index = i
    const { shared } = match
    plot.innerHTML = drawing(match, index)
    plot.setAttribute('data-wheel-updated', '')
    figure.querySelector('.figure-equation').textContent = label(shared[index])
    next.querySelector('.wheel-index').textContent = `${index + 1} of ${shared.length}`
    next.hidden = shared.length < 2
  }

  function choose(i, set) {
    if (!wheelSets.includes(set) || set === pair[1 - i]) return
    pair[i] = set
    if (set !== rim) saved[i] = set
    match = compareWheel(...pair)
    markEdge(0)
    figure.querySelector('.wheel-letters').textContent = match.vertices.join(' ')
    figure.querySelector('.figure-reading p').textContent = explain(match)
    swap.textContent = switchLabel(pair)
    selects[i].value = set
    specimens[i].innerHTML = specimen(set)
    for (const option of selects[1 - i].options) option.disabled = option.value === set
  }

  selects.forEach((select, i) => select.addEventListener('change', () => choose(i, select.value)))
  swap.addEventListener('click', () => {
    const i = pair.indexOf(rim)
    if (i < 0) return choose(1, rim)
    // The other picker may have taken the saved set in the meantime.
    const other = pair[1 - i]
    choose(i, saved[i] === other ? wheelSets.find(set => set !== other) : saved[i])
  })
  next.addEventListener('click', () => markEdge((index + 1) % match.shared.length))
  plot.addEventListener('click', event => {
    const i = match.shared.indexOf(event.target.dataset.wheelHit)
    if (i >= 0 && i !== index) markEdge(i)
  })
  controls.disabled = false
}

export const wheel = {
  id: 'erdos-sos-weak-intersections-1986',
  title: 'An edge in every intersection',
  intro: 'Sets 1 to 16 contain the hub H and at least three corners. Set 17 takes the rim alone. <span class="script-only">Choose a pair. </span>Solid dots belong to both sets. A double line marks one shared edge.',
  plate: () => drawing(initial, 0, true),
  workspace, mount,
  foot: 'Fix H–A and the other four vertices give 16 choices. One is {H, A}, which meets the rim only at A. Here two triples of corners must overlap, giving a shared spoke. Each triple contains neighbors, so set 17 also works. This gives 17 of 64. The paper rules out 18 separately.',
}
