const root = document.querySelector('.citation-body')
const form = root.querySelector('.citation-search')
const query = form.elements.q
const type = form.elements.type
const summary = form.querySelector('.citation-filtered')
const clear = summary.querySelector('button')
const filters = [...root.querySelectorAll('[data-type]')]
const empty = root.querySelector('.citation-empty')

const fold = value => value.normalize('NFKD').toLowerCase().replace(/\p{M}/gu, '')
  .replaceAll('ł', 'l').replaceAll('ø', 'o').replace(/[^\p{L}\p{N}]+/gu, ' ').trim()

const groups = [...root.querySelectorAll('.citation-group')].map(section => ({
  section, counter: section.querySelector('h2 span'),
  rows: [...section.querySelectorAll('.citation-record')].map(row => ({
    row,
    works: row.dataset.works.split(' '),
    text: fold([row.dataset.works, row.textContent, ...[...row.querySelectorAll('a')].map(a => a.getAttribute('href'))].join(' ')),
  })),
}))

let work = ''
function render() {
  const words = fold(query.value).split(' ').filter(Boolean)
  const counts = new Map()
  let shown = 0, total = 0
  for (const { section, counter, rows } of groups) {
    const active = !type.value || type.value === section.id
    let matches = 0
    for (const { row, works, text } of rows) {
      const match = (!work || works.includes(work)) && words.every(word => text.includes(word))
      row.hidden = !active || !match
      if (match) matches++
    }
    section.hidden = !active || !matches
    counter.textContent = matches
    counts.set(section.id, matches)
    total += matches
    if (active) shown += matches
  }
  counts.set('', total)
  for (const a of filters) {
    const key = a.dataset.type
    a.querySelector('span').textContent = counts.get(key)
    if (key === type.value) a.setAttribute('aria-current', 'true')
    else a.removeAttribute('aria-current')
  }
  for (const option of type.options) {
    option.textContent = option.textContent.replace(/\(\d+\)$/, `(${counts.get(option.value)})`)
  }
  summary.hidden = !query.value && !type.value && !work
  summary.querySelector('[role=status]').textContent = `${shown} ${shown === 1 ? 'record' : 'records'}${work ? ' for this work' : ''}`
  empty.hidden = shown > 0
}

function restore() {
  const params = new URLSearchParams(location.search)
  query.value = params.get('q') ?? ''
  type.value = params.get('type') ?? ''
  if (type.selectedIndex < 0) type.value = ''
  work = params.get('work') ?? ''
  render()
}

function update(push = false) {
  const url = new URL(location.href)
  for (const [key, value] of Object.entries({ q: query.value.trim(), type: type.value, work })) {
    if (value) url.searchParams.set(key, value)
    else url.searchParams.delete(key)
  }
  url.hash = ''
  if (location.href !== url.href) history[push ? 'pushState' : 'replaceState'](null, '', url)
  render()
  if (root.getBoundingClientRect().top < 0) root.scrollIntoView()
}

for (const a of filters) a.addEventListener('click', event => {
  if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey || event.button) return
  event.preventDefault()
  type.value = a.dataset.type
  update(true)
})
query.addEventListener('input', () => update())
type.addEventListener('change', () => update(true))
clear.addEventListener('click', () => {
  query.value = type.value = work = ''
  update(true)
  query.focus({ preventScroll: true })
})
form.addEventListener('submit', event => {
  event.preventDefault()
  root.querySelector('.citation-record:not([hidden]) h3 a')?.focus()
})
window.addEventListener('popstate', restore)
restore()
