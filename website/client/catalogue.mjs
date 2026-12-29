// The same projection runs at build time (including the no-script catalogue)
// and on demand in the browser. Only the object under the pointer is redrawn.
const { cos, sin, PI, sqrt, hypot } = Math
const turn = PI * 2
const models = new Map()

function model(field) {
  const vertices = [], lines = [], dots = []
  const vertex = (x, y, z) => vertices.push([x, y, z]) - 1
  const samples = (n, fn) => Array.from({ length: n }, (_, i) => fn(i / n, i))
  const loop = ids => lines.push([...ids, ids[0]])
  const grid = (n, m, fn, closed = false) => {
    const rings = samples(n, (u, i) => samples(m, v => fn(closed ? u : i / (n - 1), v * m / (m - 1))))
    for (const ring of rings) lines.push(ring)
    for (let j = 0; j < m; j++) {
      const curve = rings.map(ring => ring[j])
      if (closed) loop(curve)
      else lines.push(curve)
    }
  }

  if (field === 'algebra') {
    // A trefoil with a circular tube in its normal plane.
    const rings = samples(90, u => {
      const t = u * turn
      const x = sin(t) + 2 * sin(2*t), y = cos(t) - 2 * cos(2*t), z = -sin(3*t)
      const dx = cos(t) + 4*cos(2*t), dy = -sin(t) + 4*sin(2*t), dz = -3*cos(3*t)
      const d = hypot(dx, dy), l = hypot(dx, dy, dz)
      return samples(10, v => {
        const a = .45 * cos(v*turn), b = .45 * sin(v*turn)
        return vertex(x + a*dy/d + b*dx*dz/(d*l), y - a*dx/d + b*dy*dz/(d*l), z - b*d/l)
      })
    })
    rings.forEach((ring, i) => { if (i % 3 === 0) loop(ring) })
    for (let j = 0; j < 10; j++) loop(rings.map(ring => ring[j]))
  } else if (field === 'analysis') {
    grid(17, 26, (u, v) => {
      const x = 2*u - 1, y = 2*v - 1
      return vertex((x - y)*.8, (x + y)*.47 - .55 * sin(3.8*y + 2*x), (x + y)*.6)
    })
  } else if (field === 'combinatorics') {
    // Cyclic multiplication on 79 points.
    const circle = samples(79, u => vertex(sin(turn*u), cos(turn*u), .16 * cos(3*turn*u)))
    loop(circle)
    circle.forEach((id, i) => lines.push([id, circle[i * 2 % circle.length]]))
  } else if (field === 'dynamical-systems') {
    // Integrate a Lorenz trajectory with a midpoint step.
    let x = 1, y = 1, z = 1
    const orbit = []
    for (let i = 0; i < 3600; i++) {
      const a = x + .05*(y-x), b = y + .005*(x*(28-z)-y), c = z + .005*(x*y - 8*z/3)
      x += .1*(b-a)
      y += .01*(a*(28-c)-b)
      z += .01*(a*b - 8*c/3)
      if (i > 1800 && i % 2 === 0) orbit.push(vertex(1.05*x + .32*y, 25-z, .55*y - .3*x))
    }
    lines.push(orbit)
  } else if (field === 'geometry') {
    grid(36, 20, (u, v) => {
      const a = u*turn, b = v*turn
      const x = (1 + .43*cos(b))*cos(a), y = (1 + .43*cos(b))*sin(a), z = .43*sin(b)
      return vertex(.92*x + .39*(.55*y - .84*z), -.39*x + .92*(.55*y - .84*z), .84*y + .55*z)
    }, true)
  } else if (field === 'graph-theory') {
    // Truncating every edge of an icosahedron makes a 60-vertex cubic graph.
    const phi = (1 + sqrt(5)) / 2, base = []
    for (const a of [-1, 1]) for (const b of [-phi, phi]) base.push([0,a,b], [a,b,0], [b,0,a])
    for (const [x, y, z] of base) for (const [u, v, w] of base) {
      if (Math.abs(hypot(x-u, y-v, z-w) - 2) < .001) {
        const p = 2*x+u, q = 2*y+v, r = 2*z+w
        dots.push(vertex(.94*p - .34*r, .94*q + .34*(.94*r + .34*p), .94*(.94*r + .34*p) - .34*q))
      }
    }
    vertices.forEach(([x, y, z], i) => {
      for (let j = 0; j < i; j++) {
        const [u, v, w] = vertices[j]
        if (hypot(x-u, y-v, z-w) < 2.04) lines.push([i, j])
      }
    })
  } else if (field === 'number-theory') {
    const angle = PI * (3 - sqrt(5))
    samples(212, (u, i) => dots.push(vertex(sqrt(u)*sin(i*angle), sqrt(u)*cos(i*angle), .6 - .95*u)))
  } else if (field === 'quantum-information') {
    // A real spherical harmonic. Two nodal planes separate its four lobes.
    grid(44, 17, (u, v) => {
      const a = u*turn + .24, b = v*PI
      const r = .1 + Math.abs(cos(2*(a - .24))*sin(b)**2)
      const x = r*cos(a)*sin(b), y = r*sin(a)*sin(b), z = r*cos(b)
      return vertex(x, .92*y - .39*z, .39*y + .92*z)
    }, true)
  } else {
    // A space curve for releases in a new or unclassified field.
    loop(samples(480, u => vertex(sin(3*turn*u), cos(5*turn*u), cos(7*turn*u))))
  }

  const radius = Math.max(...vertices.map(([x, y, z]) => hypot(x, y, z)))
  return { points: vertices.map(p => p.map(n => n / radius)), lines, dots }
}

export function fieldDrawing(field, yaw = 0, pitch = 0) {
  if (!models.has(field)) models.set(field, model(field))
  const { points, lines, dots } = models.get(field)
  const c = cos(yaw), s = sin(yaw), a = cos(pitch), b = sin(pitch)
  const projected = points.map(([x, y, z]) => {
    const w = z*c - x*s
    const depth = w*a + y*b
    const scale = 50 / (1 - depth*.08)
    return {
      point: Math.round(560 + 10*scale*(x*c + z*s)) + ' ' + Math.round(560 + 10*scale*(y*a - w*b)),
      layer: depth < -.26 ? 0 : depth < .23 ? 1 : 2,
    }
  })
  // Batch all segments of the same illumination into one SVG path.
  const paths = ['', '', '', '', '', '']
  for (const line of lines) {
    let last = -1
    for (let i = 1; i < line.length; i++) {
      const { layer, point } = projected[line[i]]
      if (last !== layer) paths[layer] += 'M' + projected[line[i-1]].point + 'L'
      paths[layer] += point + ' '
      last = layer
    }
  }
  for (const i of dots) {
    const { layer, point } = projected[i]
    paths[layer + 3] += 'M' + point + 'h.1'
  }
  return paths
}

function animateFields(root) {
  const reduced = matchMedia('(prefers-reduced-motion: reduce)')
  const previews = root.querySelectorAll('[data-preview]')
  function preview(field = root.querySelector('.catalogue-field[aria-current]')?.dataset.filter ?? '') {
    for (const layer of previews) layer.classList.toggle('is-shown', layer.dataset.preview === field)
  }
  for (const svg of root.querySelectorAll('[data-figure]')) {
    const area = svg.closest('.catalogue-field') ?? svg
    const paths = svg.querySelectorAll('path')
    let yaw = 0, pitch = 0, toYaw = 0, toPitch = 0, frame = 0, last = 0
    function draw(time) {
      const step = reduced.matches ? 1 : 1 - Math.exp(-Math.max(1, time - last) / 110)
      last = time
      yaw += (toYaw - yaw) * step
      pitch += (toPitch - pitch) * step
      const done = Math.abs(toYaw-yaw) + Math.abs(toPitch-pitch) < .002
      if (done) { yaw = toYaw; pitch = toPitch }
      fieldDrawing(svg.dataset.figure, yaw, pitch).forEach((d, i) => paths[i].setAttribute('d', d))
      frame = done ? 0 : requestAnimationFrame(draw)
    }
    function turnTo(x, y) {
      if (reduced.matches) return
      toYaw = x
      toPitch = y
      if (!frame) {
        last = performance.now()
        frame = requestAnimationFrame(draw)
      }
    }
    area.addEventListener('pointermove', event => {
      if (event.pointerType === 'touch') return
      const box = area.getBoundingClientRect()
      turnTo(.38 + .72*((event.clientX-box.left)/box.width-.5), .55*((event.clientY-box.top)/box.height-.5))
    })
    area.addEventListener('pointerenter', event => {
      if (!reduced.matches && event.pointerType !== 'touch') preview(svg.dataset.figure)
    })
    area.addEventListener('pointerleave', () => { turnTo(0,0); preview() })
    area.addEventListener('focus', () => {
      turnTo(.42, -.14)
      if (!reduced.matches) preview(svg.dataset.figure)
    })
    area.addEventListener('blur', () => { turnTo(0,0); preview() })
  }
  return preview
}

const fold = text => text.normalize('NFD').replace(/\p{M}/gu, '').toLowerCase()
  .replaceAll('ł', 'l').replaceAll('ø', 'o')
const normalize = text => fold(text.normalize('NFKD')).replace(/[^\p{N}\p{L}]+/gu, ' ').trim()

function readSaved() {
  try {
    const ids = JSON.parse(localStorage.getItem('lab-saved'))
    return new Set(Array.isArray(ids) ? ids : [])
  } catch {
    return new Set()
  }
}

// Paint search hits without replacing text nodes or disturbing text selection.
// Filtering does not depend on support for the CSS Custom Highlight API.
function paintMatches(rows, terms) {
  if (!CSS.highlights || !window.Highlight) return
  const tokens = terms.filter(t => t.length >= 3)
  if (!tokens.length) return CSS.highlights.delete('catalogue-hit')
  const highlights = new Highlight()
  for (const row of rows) {
    if (row.node.hidden) continue
    for (const text of row.excerpts) {
      const plain = fold(text.data)
      if (plain.length !== text.length) continue
      for (const token of tokens) {
        const i = plain.indexOf(token)
        if (i < 0) continue
        const range = new Range()
        range.setStart(text, i)
        range.setEnd(text, i + token.length)
        highlights.add(range)
      }
    }
  }
  CSS.highlights.set('catalogue-hit', highlights)
}

function mountCatalogue() {
  const root = document.querySelector('.catalogue-index')
  const find = selector => root.querySelector(selector)
  const form = find('.catalogue-tools')
  const { q, field, proof, sort } = form.elements
  const fields = [...root.querySelectorAll('.catalogue-field')]
  const saved = find('.catalogue-saved')
  const essays = find('.catalogue-essays')
  const dense = find('.catalogue-density')
  const count = find('.catalogue-count')
  const clear = find('.catalogue-clear')
  const erase = find('.catalogue-erase')
  const share = find('.catalogue-share')
  const shareURL = find('#catalogue-url')
  const empty = find('.catalogue-empty')
  const emptyAction = empty.querySelector('button')
  const impact = find('.catalogue-impact')
  const list = find('.catalogue-list')
  const dock = find('.catalogue-dock')
  const area = root.dataset.area
  const preview = animateFields(root)
  // The number of lines in the controls depends on both width and selection.
  new ResizeObserver(() => {
    list.style.setProperty('--catalogue-scroll', dock.offsetHeight + 12 + 'px')
  }).observe(dock)

  const rows = Array.from(list.children, node => ({
    node, ...node.dataset,
    aixiv: !!node.querySelector('.catalogue-badges > a[href^="https://aixiv.online/"]'),
    title: node.querySelector('h2').textContent.trim(),
    abstract: node.querySelector('.catalogue-abstract').textContent,
    date: node.querySelector('time').dateTime,
    text: normalize([node.dataset.keywords, node.dataset.essay, node.dataset.deck, node.textContent].join(' ')),
    excerpts: [...node.querySelectorAll('h2 span, .catalogue-abstract')].map(e => e.firstChild),
  }))
  const alphabet = new Intl.Collator('en', { sensitivity: 'base', numeric: true })
  const orders = {
    impact: rows,
    cited: [...rows].sort((a, b) => b.citations - a.citations),
    newest: [...rows].sort((a, b) => b.date.localeCompare(a.date)),
    title: [...rows].sort((a, b) => alphabet.compare(a.title, b.title)),
    essay: [...rows].sort((a, b) => alphabet.compare(a.essay || a.title, b.essay || b.title)),
  }
  let order = 'impact'
  let savedOnly = false
  let readerView = false
  let showingEssays = false
  let compact = false
  let bookmarks = 0
  let editing = false

  function render() {
    const ids = readSaved()
    const terms = normalize(q.value).split(' ').filter(Boolean)
    const filtered = Boolean(q.value || proof.value || field.value !== area)
    const active = document.activeElement?.closest('.catalogue-item')
    // Let long choices wrap on small screens while retaining native menus.
    for (const select of [field, proof, sort]) {
      select.previousElementSibling.textContent = select.selectedOptions[0].textContent
    }
    const nextOrder = readerView && sort.value === 'title' ? 'essay' : sort.value
    if (order !== nextOrder) {
      order = nextOrder
      list.replaceChildren(...orders[order].map(row => row.node))
    }
    const available = new Map()
    let matches = 0
    bookmarks = 0
    for (const row of rows) {
      const bookmarked = ids.has(row.id)
      if (bookmarked) bookmarks++
      // Count all available fields, independently of the active field.
      const candidate = (!savedOnly || bookmarked)
        && (!proof.value || proof.value === row.track || proof.value === row.status)
        // A citing article can be on aiXiv even when the result itself isn't.
        && terms.every(term => term === 'aixiv' ? row.aixiv : row.text.includes(term))
      if (candidate) available.set(row.field, (available.get(row.field) || 0) + 1)
      const visible = candidate && (!field.value || field.value === row.field)
      // Retain the nodes used for highlights, focus, evidence and bookmarks.
      if (row.essay && showingEssays !== readerView) {
        row.excerpts[0].data = readerView ? row.essay : row.title
        row.excerpts[1].data = readerView ? row.deck : row.abstract
      }
      if (row.node.hidden === visible) row.node.hidden = !visible
      if (visible) matches++
    }
    for (const link of fields) {
      const key = link.dataset.filter
      const n = available.get(key) || 0
      const selected = field.value === key
      if (selected) link.setAttribute('aria-current', 'true')
      else link.removeAttribute('aria-current')
      const name = link.querySelector('.field-name').textContent
      const label = `${name}, ${n} ${n === 1 ? 'entry' : 'entries'}`
      link.setAttribute('aria-label', selected ? `${label}, clear filter` : label)
      link.querySelector('.field-count').textContent = n
    }
    preview(field.value)
    showingEssays = readerView
    const noun = matches === 1 ? 'entry' : 'entries'
    count.textContent = `${matches} ${savedOnly ? 'saved ' : ''}${noun}`
    essays?.setAttribute('aria-pressed', String(readerView))
    saved.setAttribute('aria-pressed', String(savedOnly))
    saved.querySelector('span').textContent = bookmarks
    dense.setAttribute('aria-pressed', String(compact))
    list.classList.toggle('is-compact', compact)
    erase.hidden = !q.value
    clear.hidden = !filtered || !matches
    // Saved IDs live in this browser and cannot be shared in the URL.
    share.hidden = savedOnly || !matches || (!filtered && order === 'impact' && !compact && !readerView)
    shareURL.textContent = share.hidden ? '' : location.href
    impact.hidden = order !== 'impact'
    if (impact.hidden) impact.open = false
    empty.hidden = matches > 0
    if (!matches) {
      const noSaved = savedOnly && !bookmarks
      empty.querySelector('h2').textContent = noSaved ? 'No saved entries yet' : 'No matching entries'
      empty.querySelector('p').textContent = noSaved
        ? 'Use the bookmark beside an entry to save it on this device.'
        : 'Try a different search or broaden your filters.'
      emptyAction.textContent = noSaved ? 'Show all entries' : 'Clear filters'
    }
    paintMatches(rows, terms)
    // Removing a bookmark can hide the focused row, including from another tab.
    if (active?.hidden) {
      const next = orders[order].find(row => !row.node.hidden &&
        (active.compareDocumentPosition(row.node) & Node.DOCUMENT_POSITION_FOLLOWING))
      const target = next ?? orders[order].findLast(row => !row.node.hidden)
      const button = target?.node.querySelector('.save-result') ?? emptyAction
      button.focus()
    }
  }

  function restore() {
    const params = new URLSearchParams(location.search)
    form.reset()
    q.value = params.get('q') || ''
    for (const select of [field, proof, sort]) {
      const value = params.get(select.name)
      if (Array.from(select.options).some(option => option.value === value)) select.value = value
    }
    if (area) field.value = area
    savedOnly = params.get('view') === 'saved'
    readerView = Boolean(essays && params.get('format') === 'essay')
    compact = params.get('layout') === 'compact'
    editing = false
    render()
  }

  function update(typing = false) {
    const url = new URL(location.href)
    const values = {
      q: q.value, field: area ? '' : field.value, proof: proof.value,
      sort: sort.value === 'impact' ? '' : sort.value, view: savedOnly ? 'saved' : '',
      layout: compact ? 'compact' : '',
      format: readerView ? 'essay' : '',
    }
    for (const [name, value] of Object.entries(values)) {
      if (value) url.searchParams.set(name, value)
      else url.searchParams.delete(name)
    }
    if (area && field.value !== area) {
      url.pathname = field.value ? `/fields/${field.value}/` : '/catalogue/'
      location.assign(url)
      return
    }
    if (url.href !== location.href) {
      // Keep an edit to the search field as one step in browser history.
      if (typing && editing) history.replaceState(null, '', url)
      else history.pushState(null, '', url)
    }
    editing = typing
    const scrolled = list.getBoundingClientRect().top < dock.offsetHeight - 2
    // Keep the current article in view when changing reading density.
    let anchor = list
    if (scrolled && compact !== list.classList.contains('is-compact')) {
      const top = dock.getBoundingClientRect().bottom
      anchor = orders[order].find(row => !row.node.hidden && row.node.getBoundingClientRect().bottom > top)?.node ?? list
    }
    render()
    if (scrolled) window.scrollBy(0, anchor.getBoundingClientRect().top - dock.offsetHeight)
  }

  function resetFilters() {
    q.value = proof.value = ''
    readerView = false
    field.value = area
    update()
    q.focus({ preventScroll: true })
  }

  function emptySearch() {
    q.value = ''
    update()
    q.focus({ preventScroll: true })
  }

  form.addEventListener('submit', event => {
    event.preventDefault()
    editing = false
    list.querySelector('.catalogue-item:not([hidden]) h2 a')?.focus()
  })
  q.addEventListener('input', () => update(true))
  q.addEventListener('blur', () => { editing = false })
  q.addEventListener('keydown', event => {
    if (event.isComposing) return
    if (event.key === 'Escape' && q.value) {
      event.preventDefault()
      emptySearch()
    } else if (event.key === 'ArrowDown') {
      event.preventDefault()
      list.querySelector('.catalogue-item:not([hidden]) h2 a')?.focus()
    }
  })
  erase.addEventListener('click', emptySearch)
  for (const link of fields) {
    link.addEventListener('click', event => {
      // The unenhanced links and modified clicks still open durable field pages.
      if (event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return
      event.preventDefault()
      field.value = field.value === link.dataset.filter ? '' : link.dataset.filter
      update()
      // Reveal the first record even when the field index fills a short screen.
      if (event.detail && field.value) {
        const first = list.querySelector('.catalogue-item:not([hidden])') ?? empty
        const top = Math.min(dock.getBoundingClientRect().top,
          first.getBoundingClientRect().bottom + 12 - innerHeight)
        if (top > 0) window.scrollBy({ top, behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth' })
      }
    })
  }
  for (const select of [field, proof, sort]) select.addEventListener('change', () => update())
  saved.addEventListener('click', () => { savedOnly = !savedOnly; update() })
  essays?.addEventListener('click', () => { readerView = !readerView; update() })
  dense.addEventListener('click', () => { compact = !compact; update() })
  clear.addEventListener('click', resetFilters)
  emptyAction.addEventListener('click', () => {
    if (!bookmarks) savedOnly = false
    resetFilters()
  })
  function dismissImpact(event) {
    if (!impact.contains(event.target)) impact.open = false
  }
  impact.addEventListener('toggle', () => {
    if (impact.open) impact.querySelector('p').scrollIntoView({ block: 'nearest' })
  })
  document.addEventListener('click', dismissImpact)
  document.addEventListener('focusin', dismissImpact)
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && impact.open) {
      impact.open = false
      impact.querySelector('summary').focus()
    }
  })
  window.addEventListener('lab-saved', render)
  window.addEventListener('popstate', restore)
  window.addEventListener('pageshow', event => { if (event.persisted) restore() })
  restore()
  if (location.hash === '#find') q.focus()
  // Links from search, the reading list and recent work go straight to the
  // requested records. Leave fragments and history restoration to the browser.
  else if (!area && !location.hash && (q.value || field.value || proof.value || savedOnly || compact || order !== 'impact')
    && performance.getEntriesByType('navigation')[0]?.type === 'navigate') {
    dock.scrollIntoView()
  }
}

if (typeof document !== 'undefined') mountCatalogue()
