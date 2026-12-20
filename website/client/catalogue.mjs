const root = document.querySelector('.catalogue-index')
const find = selector => root.querySelector(selector)
const form = find('.catalogue-tools')
const { q, field, proof, sort } = form.elements
const saved = find('.catalogue-saved')
const count = find('.catalogue-count')
const clear = find('.catalogue-clear')
const empty = find('.catalogue-empty')
const list = find('.catalogue-list')
const area = root.dataset.area
const normalize = text => text.normalize('NFKD').replace(/\p{M}/gu, '').toLowerCase()
  .replace(/[\p{P}\s]+/gu, ' ').trim()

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
  if (order !== sort.value) {
    order = sort.value
    list.replaceChildren(...orders[order].map(row => row.node))
  }
  let matches = 0
  let bookmarks = 0
  for (const row of rows) {
    const bookmarked = ids.has(row.id)
    if (bookmarked) bookmarks++
    const visible = (!savedOnly || bookmarked) && (!field.value || field.value === row.field)
      && (!proof.value || proof.value === row.track || proof.value === row.status)
      && terms.every(term => row.text.includes(term))
    row.node.hidden = !visible
    if (visible) matches++
  }
  count.textContent = `${matches} ${matches === 1 ? 'entry' : 'entries'}`
  saved.setAttribute('aria-pressed', String(savedOnly))
  saved.querySelector('span').textContent = bookmarks
  clear.hidden = !filtered
  empty.hidden = matches > 0
  if (!matches) {
    const noSaved = savedOnly && !bookmarks
    empty.querySelector('h2').textContent = noSaved ? 'No saved entries yet' : 'No matching entries'
    empty.querySelector('p').textContent = noSaved
      ? 'Use the bookmark beside an entry to save it on this device.'
      : 'Try a different search or broaden your filters.'
    empty.querySelector('button').textContent = noSaved ? 'Show all entries' : 'Clear filters'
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
empty.querySelector('button').addEventListener('click', () => {
  if (savedOnly && saved.querySelector('span').textContent === '0') savedOnly = false
  resetFilters()
})
window.addEventListener('lab-saved', render)
window.addEventListener('popstate', restore)
window.addEventListener('pageshow', event => { if (event.persisted) restore() })
restore()
form.hidden = saved.hidden = false
if (location.hash === '#find') q.focus()
