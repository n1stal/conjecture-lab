const root = document.querySelector('.catalogue-index')
const find = selector => root.querySelector(selector)
const form = find('.catalogue-tools')
const { q, field, proof, sort } = form.elements
const saved = find('.catalogue-saved')
const count = find('.catalogue-count')
const clear = find('.catalogue-clear')
const share = find('.catalogue-share')
const shareURL = find('#catalogue-url')
const empty = find('.catalogue-empty')
const emptyAction = empty.querySelector('button')
const impact = find('.catalogue-impact')
const list = find('.catalogue-list')
const area = root.dataset.area
const normalize = text => text.normalize('NFKD').replace(/\p{M}/gu, '').toLowerCase()
  .replaceAll('ł', 'l').replaceAll('ø', 'o').replace(/[\p{P}\s]+/gu, ' ').trim()

const rows = Array.from(list.children, node => ({
  node, ...node.dataset,
  title: node.querySelector('h2').textContent.trim(),
  date: node.querySelector('time').dateTime,
  text: normalize(node.dataset.keywords + ' ' + node.textContent),
}))
const alphabet = new Intl.Collator('en', { sensitivity: 'base', numeric: true })
const orders = {
  impact: rows,
  newest: [...rows].sort((a, b) => b.date.localeCompare(a.date)),
  title: [...rows].sort((a, b) => alphabet.compare(a.title, b.title)),
}
let order = 'impact'
let savedOnly = false
let bookmarks = 0
let editing = false

function readSaved() {
  try {
    const ids = JSON.parse(localStorage.getItem('lab-saved'))
    return new Set(Array.isArray(ids) ? ids : [])
  } catch {
    return new Set()
  }
}

function render() {
  const ids = readSaved()
  const terms = normalize(q.value).split(' ')
  const filtered = Boolean(q.value || proof.value || field.value !== area)
  const active = document.activeElement?.closest('.catalogue-item')
  if (order !== sort.value) {
    order = sort.value
    list.replaceChildren(...orders[order].map(row => row.node))
  }
  let matches = 0
  bookmarks = 0
  for (const row of rows) {
    const bookmarked = ids.has(row.id)
    if (bookmarked) bookmarks++
    const visible = (!savedOnly || bookmarked) && (!field.value || field.value === row.field)
      && (!proof.value || proof.value === row.track || proof.value === row.status)
      && terms.every(term => row.text.includes(term))
    row.node.hidden = !visible
    if (visible) matches++
  }
  count.textContent = `${matches} ${savedOnly ? 'saved ' : ''}${matches === 1 ? 'entry' : 'entries'}`
  saved.setAttribute('aria-pressed', String(savedOnly))
  saved.querySelector('span').textContent = bookmarks
  clear.hidden = !filtered || !matches
  // Saved IDs live in this browser and cannot be shared in the URL.
  share.hidden = savedOnly || !matches || (!filtered && order === 'impact')
  shareURL.textContent = share.hidden ? '' : location.href
  impact.hidden = order !== 'impact'
  empty.hidden = matches > 0
  if (!matches) {
    const noSaved = savedOnly && !bookmarks
    empty.querySelector('h2').textContent = noSaved ? 'No saved entries yet' : 'No matching entries'
    empty.querySelector('p').textContent = noSaved
      ? 'Use the bookmark beside an entry to save it on this device.'
      : 'Try a different search or broaden your filters.'
    emptyAction.textContent = noSaved ? 'Show all entries' : 'Clear filters'
  }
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
  editing = false
  render()
}

function update(typing = false) {
  const url = new URL(location.href)
  const values = {
    q: q.value, field: area ? '' : field.value, proof: proof.value,
    sort: sort.value === 'impact' ? '' : sort.value, view: savedOnly ? 'saved' : '',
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
  render()
}

function resetFilters() {
  q.value = proof.value = ''
  field.value = area
  update()
  q.focus()
}

form.addEventListener('submit', event => {
  event.preventDefault()
  editing = false
})
q.addEventListener('input', () => update(true))
q.addEventListener('blur', () => { editing = false })
for (const select of [field, proof, sort]) select.addEventListener('change', () => update())
saved.addEventListener('click', () => {
  savedOnly = !savedOnly
  update()
})
clear.addEventListener('click', resetFilters)
emptyAction.addEventListener('click', () => {
  if (!bookmarks) savedOnly = false
  resetFilters()
})
window.addEventListener('lab-saved', render)
window.addEventListener('popstate', restore)
window.addEventListener('pageshow', event => { if (event.persisted) restore() })
restore()
if (location.hash === '#find') q.focus()
