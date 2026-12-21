// Stanley–Zanello, Conjecture 1.1(iv). See PalomarPackages/StanleyZanello/
// PROOF.md, §§1 and 5, at fd342d82b13372a41d92fd246e77983bcb55b44f.
// The finite examples fix k at five. The proof supplies the uniform
// threshold for sufficiently large widths.
const widths = [4, 5, 6, 7]
const lists = new Map()
const series = new Map()

// Each horizontal row gives one part. The southeast boundary is a lattice
// path and bijectively determines the diagram, including the empty diagram.
function partitions(rows, width) {
  const key = rows + '/' + width
  if (lists.has(key)) return lists.get(key)
  const byArea = Array.from({ length: rows * width + 1 }, () => [])
  function visit(parts, area, max) {
    byArea[area].push(parts)
    if (parts.length === rows) return
    for (let n = max; n > 0; --n) visit([...parts, n], area + n, n)
  }
  visit([], 0, width)
  // Begin with a path with many turns when several choices have equal area.
  for (const list of byArea) list.sort((a, b) => new Set(b).size - new Set(a).size)
  lists.set(key, byArea)
  return byArea
}

export function shifts(A) {
  if (!widths.includes(A)) throw new RangeError('Choose a width from 4 to 7')
  const values = []
  for (let s = 0; 2 * s <= 5 * A; ++s) {
    if ((5 * A - 2 * s) % 3 === 0) values.push(s)
  }
  return values
}

export function centered(A, s) {
  const key = A + '/' + s
  if (!shifts(A).includes(s)) throw new RangeError('The two rectangles must have the same shifted center')
  if (series.has(key)) return series.get(key)
  const N = 5 * A
  const B = (N - 2 * s) / 3
  const first = partitions(5, A)
  const second = partitions(3, B)
  const columns = first.map((a, n) => {
    const b = second[n - s] ?? []
    return { n, a, b, d: a.length - b.length }
  })
  const drops = columns.filter(({ n, d }) => n > 0 && 2 * n <= N && d < columns[n - 1].d)
    .map(c => c.n)
  // Keep the A=4 dip in view when changing to A=7 at the same shift.
  const focus = drops[0] ?? (s === 7 ? 9 : s || columns.find(c => c.d > 0)?.n || 0)
  const data = { A, B, s, N, columns, drops, focus }
  series.set(key, data)
  return data
}

// Fix one decomposition of s for the comparison of successive counts.
export function twosAndThrees(s) {
  if (s === 1) return null
  const first = s % 2 ? [3] : []
  return first.concat(Array((s - (first[0] ?? 0)) / 2).fill(2))
}

const opening = () => centered(4, 1)
const each = (array, f) => array.map(f).join('')
const times = (count, f) => Array.from({ length: count }, (_, i) => f(i)).join('')
const round = x => Math.round(x * 100) / 100
const blue = 'var(--figure-blue)', copper = 'var(--figure-orange)'
const paper = 'var(--figure-paper)', ink = 'var(--figure-ink)', wire = 'var(--figure-wire)'

// Coordinates are cell corners on the flat drawing, transformed as a group.
// A diagram touches the back corner. The path always runs from the far
// right to the far left, including horizontal and vertical border steps.
function lattice(rows, width, parts, color, size, cx, cy, small = false) {
  const columns = width
  const d = rows + columns
  const unit = size / d, rise = unit * .555
  const left = cx + (rows - columns) * unit / 2
  const top = cy - d * rise / 2
  const hasShape = parts != null
  const length = i => parts?.[i] ?? 0
  const row = i => 'M0 ' + i + 'H' + columns
  const col = i => 'M' + i + ' 0V' + rows
  const grid = times(rows + 1, row) + times(columns + 1, col)
  const path = 'M' + columns + ' 0' + times(rows, i => 'H' + length(i) + 'v1') + 'H0'
  const faces = times(rows, i => length(i) ? 'M0 ' + i + 'h' + length(i) + 'v1H0Z' : '')
  // One set of finely ruled diagonals stops exactly at each row boundary.
  const strokes = small ? 4 : 6
  const hatch = times(rows, i => length(i)
    ? times(strokes, j => 'M0 ' + round(i + (j + .5) / strokes) + 'H' + length(i))
    : '')
  const tiles = times(rows, i => times(length(i), j => 'M' + j + ' ' + i + 'h1v1h-1Z'))
  const boundary = 'M0 0H' + columns + 'V' + rows + 'H0Z'
  const edge = 'M' + columns + ' 0V' + rows + 'H0'
  const transform = [unit, rise, -unit, rise, left, top].map(round).join(' ')
  const lift = round(Math.min(7, unit * .3))
  const weight = small ? .085 : .064
  // Width zero has a single three-step boundary and no squares.
  const posts = width ? [[columns,0], [0,rows]] : [[0,0],[0,1],[0,2],[0,3]]
  const ends = posts.map(([x,y]) =>
    '<circle cx="' + round(left + unit * (x-y)) + '" cy="' + round(top + rise * (x+y)) +
      '" r="' + (small ? 5 : 3.2) + '" stroke="' + paper + '" stroke-width="1.7" fill="' + color + '"/>').join('')
  return `<g data-sz-grid="${rows} ${width}" data-sz-parts="${hasShape ? parts.join(' ') : 'outside'}" fill="none">
    <g transform="translate(0 ${lift})">
      <path d="${edge}" transform="matrix(${transform})" stroke="${color}" opacity=".36" stroke-width="${weight}"/>
    </g>
    <g transform="matrix(${transform})" stroke-width="${weight}">
      <path d="${boundary}" fill="${paper}" stroke="${wire}"/>
      <path d="${grid}" stroke="${wire}" stroke-opacity=".64" stroke-width=".046"/>
      ${faces ? `<path d="${faces}" fill="${color}" fill-opacity=".72"/>
        <path d="${hatch}" stroke="${color}" stroke-width=".082"/>
        <path d="${tiles}" stroke="${paper}" stroke-width=".058"/>` : ''}
      ${hasShape ? `<path d="${path}" stroke="${paper}" stroke-width=".28"/>
        <path d="${path}" class="sz-edge" pathLength="100" stroke="${color}" stroke-width="${width ? '.16' : '.075'}"/>` :
        `<path d="${boundary}" stroke="${wire}" stroke-width=".07" stroke-dasharray=".22 .18"/>`}
    </g>${hasShape ? ends : ''}
  </g>`
}

const scale = (N, i) => 138 + (i + .5) * 348 / (N + 1)
const text = (x, y, value, color, size = 22, anchor = 'start') =>
  `<text x="${round(x)}" y="${y}" font-family="var(--serif,serif)" font-size="${size}" text-anchor="${anchor}" fill="${color}">${value}</text>`

// The three adjacent columns under the ruler are enlarged at left. The
// active column moves to the edge of this strip at degree zero or N.
function lens({ A, B, N, columns }, n) {
  const start = Math.max(0, Math.min(n-1,N-2))
  const trio = columns.slice(start,start+3)
  const center = 19 + 40*(n-start)
  const row = (y, field, label, color) =>
    text(59,y-40,label,color,24,'middle') +
    each(trio, (c,i) => text(19+i*40,y-5,field==='d' ? c.d : c[field].length,color,28,'middle'))
  return `<rect x="${center-18}" y="48" width="36" height="34" fill="${blue}" opacity=".115"/>
    <rect x="${center-18}" y="138" width="36" height="34" fill="${copper}" opacity=".11"/>
    <rect x="${center-18}" y="228" width="36" height="34" fill="${ink}" opacity=".11"/>
    ${row(78,'a','5 × ' + A,blue)}
    ${row(168,'b','3 × ' + B,copper)}
    ${row(258,'d','Difference',ink)}
    ${each(trio, (c,i) => text(19+i*40,295,c.n,'var(--figure-muted)',24,'middle'))}`
}

// The three rows share both axes. With short stacks, each engraved rule
// is one count. Larger examples use solid bars to avoid subpixel stripes.
function chart(data, degree) {
  const { columns, drops, N, s } = data
  const stride = 348 / columns.length
  const step = 68 / Math.max(...columns.map(c => c.a.length))
  const x = n => scale(N,n)
  const bar = stride * .78
  const row = (color, values, y, j) => {
    let silhouettes = '', ticks = '', inactive = ''
    values.forEach((v, i) => {
      const l = round(x(i) - bar/2)
      if (!v) {
        if (j === 1 && (i < s || i > N-s)) inactive += 'M' + l + ' ' + (y-3) + 'h' + round(bar)
        return
      }
      silhouettes += 'M' + l + ' ' + y + 'v-' + round(step*v) + 'h' + round(bar) + 'V' + y + 'Z'
      if (step > 3) ticks += times(v-1,k => 'M' + l + ' ' + round(y-(k+1)*step) + 'h' + round(bar))
    })
    return `<g data-sz-row="${j}">
      <path d="M138 ${y}H486" stroke="${wire}"/>
      <path d="${silhouettes}" fill="${color}" fill-opacity=".92"/>
      ${ticks ? `<path d="${ticks}" stroke="${paper}" stroke-width=".88" opacity=".8"/>` : ''}
      ${inactive ? `<path d="${inactive}" stroke="${wire}" stroke-width="1.7" stroke-dasharray="2 2"/>` : ''}
    </g>`
  }
  const pointer = round(x(degree))
  return `<svg class="figure-drawing sz-chart" viewBox="0 0 500 302" role="img" focusable="false"
    aria-label="${chartLabel(data,degree)}">
    <g data-sz-track transform="translate(${pointer} 0)">
      <rect x="${-round(stride/2)}" y="2" width="${round(stride)}" height="258" fill="${ink}" opacity=".11"/>
    </g>
    <path d="M312 0V262" stroke="${wire}" stroke-width="1.25" stroke-dasharray="4 4"/>
    ${row(blue, columns.map(c => c.a.length), 78, 0)}
    ${row(copper, columns.map(c => c.b.length), 168, 1)}
    ${row(ink, columns.map(c => c.d), 258, 2)}
    <g data-sz-track transform="translate(${pointer} 0)" fill="${ink}">
      <path d="M0 2V260" stroke="${paper}" stroke-width="4" opacity=".74"/>
      <path d="M0 2V260" stroke="${ink}" stroke-width="1.6"/>
      <path d="M-6 0H6L0 8ZM-6 267H6L0 259Z"/>
    </g>
    ${each(drops, i => `<path transform="translate(${round(x(i))} ${round(248-step*columns[i].d)})"
      data-sz-drop="${i}" d="M0 -6L5 0L0 6L-5 0Z" fill="${copper}" stroke="${paper}" stroke-width="1.5"/>`)}
    ${[0,N/2,N].map(n => text(x(n),295,n,ink,25,'middle')).join('')}
    <g class="sz-lens">${lens(data,degree)}</g>
  </svg>`
}


function plate() {
  const { columns } = opening()
  const { a, b } = columns[9]
  const pile = each(columns, ({ d, n }) =>
    times(d, j => `M${88+n*20} ${352-18*j}h16v-14h-16Z`))
  return `<svg class="figure-thumbnail" aria-hidden="true" focusable="false"
    viewBox="0 0 600 400" preserveAspectRatio="xMidYMid slice">
    <path d="M160 96V189M440 79V241" stroke="${wire}" stroke-dasharray="3 5"/>
    ${lattice(3, 6, b[0], copper, 280, 300, 215, true)}
    ${lattice(5, 4, a[0], blue, 280, 300, 88, true)}
    <g transform="translate(4 24)">
      <path d="M75 354H524M296 274V366" stroke="${wire}" stroke-dasharray="3 4"/>
      <path d="${pile}" fill="${blue}"/>
      <path d="M116 337l7 10-7 10-7-10Z" stroke="${paper}" fill="${copper}"/>
    </g>
  </svg>`
}

const equation = c => c.a.length + ' − ' + c.b.length + ' = ' + c.d
const chartLabel = ({ A, B, s, N, columns, drops }, n) =>
  `Counts in the 5 by ${A} box, the 3 by ${B} box shifted by ${s}, and their difference. Common center ${N/2}. ` +
  (drops.length ? `Drops on the way to the center at ${drops.join(', ')}. ` : 'No drop before the center. ') +
  `At degree ${n}, ${equation(columns[n])}.`
const score = c => `<span>${c.a.length}</span> − <span>${c.b.length}</span> = ${c.d}`
const say = s => s.replace(' − ', ' minus ').replace(' = ', ' equals ')
const squares = n => n + (n === 1 ? ' square' : ' squares')
function specimen(data, n, board, index) {
  const first = board === 0
  const rows = first ? 5 : 3
  const width = first ? data.A : data.B
  const area = first ? n : n - data.s
  const options = data.columns[n][first ? 'a' : 'b']
  const total = options.length
  const parts = options[index]
  const name = rows + ' by ' + width
  const step = total > 1
  const word = total ? (area ? parts.join(' + ') : 'Empty shape') : (area < 0 ? 'Before start' : 'Past end')
  const count = total ? (step ? `Shape ${index+1} of ${total}` : 'One shape') : 'No shapes'
  const color = first ? blue : copper
  const shown = `${name} box. ${total ? squares(area) + '. ' : ''}${word}. ${count}.`
  return {
    enabled: step,
    label: (step ? 'Show another partition. ' : '') + shown,
    html: `<span class="sz-area">${total ? squares(area) : 'Outside list'}</span>
      <svg viewBox="0 0 200 122" aria-hidden="true" focusable="false">
        ${lattice(rows, width, parts, color, 178, 100, 58)}
      </svg>
      <span class="sz-parts">${word}</span>
      <span class="sz-count">${count}${step ? '<span aria-hidden="true" class="script-only"> ↻</span>' : ''}</span>`,
  }
}

function verdict({ s, A, B, N, columns, drops }) {
  if (s === 1) return '<strong>A dip at the start.</strong> The empty orange shape counts once, at degree 1. It cancels the only one-square shape in blue. The differences begin <b>1, 0, 1</b>.'
  if (drops.length) {
    const n = drops[0]
    const values = columns.slice(n-1,n+2).map(c => c.d).join(', ')
    return `<strong>A later dip.</strong> Degrees ${n-1}, ${n} and ${n+1} give <b>${values}</b>. ` +
      (A === 4 ? 'Keep shift 7 and try width 7.' : 'Small widths can still fail near the center.')
  }
  const peak = columns[Math.floor(N/2)].d
  return `<strong>One peak, ties allowed.</strong> The differences rise to ${peak} and fall symmetrically. ` +
    (A === 7 && s === 7 ? `Degrees 8, 9 and 10 now give <b>${columns.slice(8,11).map(c => c.d).join(', ')}</b>.` :
      B === 0 ? 'Only the empty shape fits the second box.' :
      `The list starts <b>${columns.slice(0,3).map(c => c.d).join(', ')}</b>.`)
}

function initialSteps({ s, A }) {
  const terms = twosAndThrees(s)
  const blocks = terms ?? [1]
  const caption = terms == null ? '1 cannot be made from twos and threes' : s === 0 ? 'Zero needs no parts' : s + ' = ' + terms.join(' + ')
  const strip = !s ? '' : `<svg width="${blocks.length*32}" height="76" viewBox="0 0 ${blocks.length * 32} 76" aria-hidden="true" focusable="false">
    ${each(blocks, (height, j) => `<g transform="translate(${j*32+4} 2)" stroke="${height===2 ? blue : copper}" fill="none">
      ${times(height, i => `<rect y="${24*i}" width="24" height="24" stroke-width="1.7" ${height===1 ? 'stroke-dasharray="4 3"' : ''}/>
        <path transform="translate(0 ${24*i})" d="M3 21l18-18m-18 9l9-9m0 18l9-9" opacity=".53"/>`)}
    </g>`)}
  </svg>`
  let comparison
  if (s === 1) comparison = 'To match the empty orange shape at degree 1, we would need an extra blue shape with one square and no column of height 1. There is none.'
  else if (s > A) comparison = `The orange list starts after degree ${A}. The early blue counts stand alone.`
  else if (s === 0) comparison = 'At shift zero every extra orange shape already fits in blue. No columns need to be added.'
  else comparison = 'Add the columns shown to each extra orange shape, then sort by height. Each gives a distinct extra blue shape. Removing those columns recovers the original.'
  return `<p>The lattice path traces the row ends of a Young diagram, longest row first. To compare adjacent counts, add a column of height 1 to each previous shape. Through degree ${A} this always fits. The increase counts the shapes left over, those with no column of height 1.</p>
    <p>These extra shapes use columns of height 2 to 5 in blue, 2 or 3 in orange. To pair them, make up the shift with twos and threes. Every nonnegative integer except 1 works.</p>
    <div class="sz-strip">${strip}<b>${caption}</b></div>
    <p>${comparison}</p>
    <p>Beyond degree ${A} the proof needs a different estimate. At width 4, shift 4 yields a single peak. Shift 7 gives <b>10, 9, 10</b> at degrees 8 through 10. Widen the first box to 7 at that same shift and those counts become <b>16, 19, 23</b>.</p>`
}

function table({ A, B, s, columns }, n) {
  return `<table class="sz-table">
    <caption>Start the 3 × ${B} counts at degree ${s}. Subtract them from the 5 × ${A} counts. Outside the shifted list use zero.</caption>
    <thead><tr><th scope="col">Degree</th><th scope="col">5 × ${A}</th><th scope="col">3 × ${B}</th><th scope="col">Net</th></tr></thead>
    <tbody>${each(columns, c => `<tr${n===c.n ? ' aria-current="true"' : ''}>
      <th scope="row">${c.n}</th><td>${c.a.length}</td><td>${c.b.length}</td><td>${c.d}</td></tr>`)}</tbody>
  </table>`
}

function choices(values, key, current) {
  return each(values, v => `<button type="button" data-sz-${key}="${v}" aria-pressed="${current===v}">${v}</button>`)
}
const relation = ({B, s, N}) =>
  `Half the difference in box areas gives the shift, (${N} − ${3*B}) / 2 = ${s}. Both lists center on ${N/2}.`
function jumpTarget({ N, drops, focus }, n) {
  const middle = Math.floor(N/2)
  if (n !== middle) return [middle, N % 2 ? 'See the middle pair' : 'See the center']
  if (focus === n) return [0, 'See the start']
  return [focus, drops.length ? 'See the dip' : 'Back to degree ' + focus]
}

function workspace() {
  const data = opening()
  const { A, B, N, columns, s } = data
  const n = data.focus
  return `<fieldset class="figure-controls sz-params script-only" disabled aria-label="Two centered rectangles">
    <div role="group" aria-label="Width A">
      <span class="figure-label">Width A</span>
      <div class="figure-choices">${choices(widths, 'width', A)}</div>
    </div>
    <div role="group" aria-label="Shift">
      <span class="figure-label">Shift <span class="sz-width">B = ${B}</span></span>
      <div class="figure-choices sz-options">${choices(shifts(A), 'shift', s)}</div>
    </div>
  </fieldset>
  <div class="figure-workspace sz-work">
    <div class="figure-plot">
      <div class="sz-scope">${chart(data, n)}</div>
      <fieldset class="figure-controls sz-slider script-only" disabled aria-label="Read a column">
        <label><span class="figure-label">Degree <span data-display="degree">${n}</span></span>
          <input type="range" min="0" max="${N}" value="${n}" aria-label="Degree" step="1"
            style="--progress:${100*n/N}%" autocomplete="off"></label>
        <button type="button" class="sz-jump">${jumpTarget(data,n)[1]}</button>
      </fieldset>
    </div>
    <div class="figure-pane">
      <div class="sz-equation">
        <span class="figure-label">Degree <span class="sz-n">${n}</span></span>
        <strong class="figure-equation">${score(columns[n])}</strong>
      </div>
      <div class="sz-boards">${[0,1].map(board => {
        const {html, label} = specimen(data,n,board,0)
        return `<button type="button" class="sz-board" aria-label="${label}" disabled>${html}</button>`
      }).join('')}</div>
      <div class="figure-reading">
        <span aria-live="polite" aria-atomic="true" class="figure-transcript">${say(equation(columns[n]))}</span>
        <p>${verdict(data)}</p>
      </div>
    </div>
  </div>
  <p class="sz-relation"><span>${relation(data)}</span> Diamonds mark drops before or at the center.</p>
  <div class="sz-notes">
    <details><summary>Why one step is different</summary><div class="sz-proof">${initialSteps(data)}</div></details>
    <details><summary>Read all the counts</summary><div class="sz-list">${table(data, n)}</div></details>
  </div>`
}


function mount(figure) {
  const find = s => figure.querySelector(s)
  const all = s => [...figure.querySelectorAll(s)]
  const scope = find('.sz-scope')
  const slider = find('.sz-slider input')
  const jump = find('.sz-jump')
  const tabs = find('.sz-params')
  const boards = all('.sz-board')
  const live = find('.figure-transcript')
  const indices = [0, 0]
  let data = opening()
  let n = data.focus

  function setSliderInset() {
    slider.style.setProperty('--sz-lo',scale(data.N,0)/5 + '%')
    slider.style.setProperty('--sz-hi',100-scale(data.N,data.N)/5 + '%')
  }

  function setShape(board, i) {
    const button = boards[board]
    const { html, label, enabled } = specimen(data,n,board,i)
    button.innerHTML = html
    button.setAttribute('aria-label', label)
    button.disabled = !enabled
    indices[board] = i
  }

  function inspect(degree) {
    if (!Number.isInteger(degree) || degree < 0 || degree > data.N) return
    n = degree
    slider.value = n
    slider.style.setProperty('--progress', 100 * n / data.N + '%')
    for (const display of all('.sz-n, [data-display="degree"]')) display.textContent = n
    const eq = equation(data.columns[n])
    find('.figure-equation').innerHTML = score(data.columns[n])
    const label = chartLabel(data,n)
    scope.firstElementChild.setAttribute('aria-label', label)
    for (const marker of all('[data-sz-track]')) marker.setAttribute('transform', 'translate(' + round(scale(data.N,n)) + ' 0)')
    find('.sz-lens').innerHTML = lens(data,n)
    jump.textContent = jumpTarget(data,n)[1]
    for (const b of [0,1]) setShape(b,0)
    const table = find('.sz-table')
    table.querySelector('[aria-current]')?.removeAttribute('aria-current')
    table.tBodies[0].rows[n].setAttribute('aria-current','true')
    live.textContent = label.replace(eq,say(eq))
  }

  function setPair(A,s) {
    const sameShift = data.s === s
    if (sameShift && data.A === A) return inspect(data.focus)
    const previous = data
    data = centered(A,s)
    if (A !== previous.A) {
      for (const b of all('[data-sz-width]')) b.setAttribute('aria-pressed', Number(b.dataset.szWidth)===A)
      find('.sz-options').innerHTML = choices(shifts(A), 'shift', s)
    } else {
      for (const b of all('[data-sz-shift]')) b.setAttribute('aria-pressed', Number(b.dataset.szShift)===s)
    }
    const selected = sameShift && n <= data.N ? n : data.focus
    slider.max = data.N
    setSliderInset()
    find('.sz-width').textContent = 'B = ' + data.B
    scope.innerHTML = chart(data,selected)
    find('.sz-relation span').textContent = relation(data)
    find('.figure-reading p').innerHTML = verdict(data)
    find('.sz-proof').innerHTML = initialSteps(data)
    find('.sz-list').innerHTML = table(data,selected)
    inspect(selected)
  }

  tabs.addEventListener('click', event => {
    const b = event.target.closest('button')
    if (!b) return
    if (b.hasAttribute('data-sz-width')) {
      const A = Number(b.dataset.szWidth)
      const options = shifts(A)
      setPair(A,options.includes(data.s) ? data.s : options[0])
    } else {
      setPair(data.A, Number(b.dataset.szShift))
    }
  })
  slider.addEventListener('input', () => inspect(slider.valueAsNumber))
  jump.addEventListener('click', () => inspect(jumpTarget(data,n)[0]))
  for (const [j, b] of boards.entries()) {
    b.addEventListener('click', () => {
      const count = data.columns[n][j===0?'a':'b'].length
      if (count < 2) return
      setShape(j,(indices[j]+1)%count)
      live.textContent = b.getAttribute('aria-label').replace('Show another partition. ', '')
    })
  }
  // An optional ruler drag shares the exact states of the native range.
  function coordinate(event) {
    const rect = scope.getBoundingClientRect()
    return (event.clientX - rect.left) * 500 / rect.width
  }
  function scrub(event) {
    const index = Math.floor((coordinate(event) - 138) * (data.N + 1) / 348)
    const degree = Math.max(0, Math.min(data.N, index))
    if (degree !== n) inspect(degree)
  }
  let pointer
  scope.addEventListener('pointerdown', event => {
    if (!event.isPrimary || event.button !== 0) return
    scope.setPointerCapture(event.pointerId)
    const x = coordinate(event)
    const first = Math.max(0, Math.min(n - 1, data.N - 2))
    // The enlarged trio is a set of tap targets. Resolve its indices once
    // so the window cannot move under a finger as the selection changes.
    const target = x < 125 ? first + Math.min(2, Math.floor(x / 40)) : null
    const dragging = target == null && event.pointerType !== 'touch'
    pointer = { id: event.pointerId, x: event.clientX, y: event.clientY, target, dragging }
    if (dragging) scrub(event)
  })
  scope.addEventListener('pointermove', event => {
    if (pointer?.id !== event.pointerId || pointer.target != null) return
    // Wait for a horizontal gesture. A vertical swipe belongs to the page.
    if (!pointer.dragging) {
      const dx = Math.abs(event.clientX - pointer.x)
      const dy = Math.abs(event.clientY - pointer.y)
      if (dx < Math.max(5, dy)) return
      pointer.dragging = true
    }
    scrub(event)
  })
  scope.addEventListener('pointerup', event => {
    if (pointer?.id !== event.pointerId) return
    const { x, y, target, dragging } = pointer
    pointer = null
    if (!dragging && Math.hypot(event.clientX - x, event.clientY - y) > 8) return
    if (target == null) scrub(event)
    else if (target !== n) inspect(target)
  })
  scope.addEventListener('lostpointercapture', event => {
    if (pointer?.id === event.pointerId) pointer = null
  })
  slider.max = data.N
  slider.value = n
  setSliderInset()
  for (const controls of all('.figure-controls')) controls.disabled = false
}

export const stanley = {
  id: 'stanley-zanello-unimodality',
  title: 'What the empty shape takes away',
  intro: 'At degree n, count staircases of n squares in the blue box. Subtract those with n − shift squares in the orange box. <span class="script-only">Move the ruler to 2, then tap the blue shape to split 2 into 1 + 1.</span>',
  plate, workspace, mount,
  foot: 'For each fixed k ≥ 5, the Lean proof compares k rows with k − 2. Once A is sufficiently large, the differences are nonnegative and unimodal exactly when the shift differs from 1. One bound works for every width B giving a nonnegative integer shift. Stanley and Zanello proved the case k = 5. Koutschan, Uncu and Wong treated 6 and 7.',
}
