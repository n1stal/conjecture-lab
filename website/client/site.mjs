const storageKey = 'lab-saved'
const feedback = document.querySelector('.feedback')
let timer
function announce(message) {
  if (!feedback) return
  clearTimeout(timer)
  feedback.textContent = message
  timer = setTimeout(() => { feedback.textContent = '' }, 3000)
}

function savedIds() {
  try {
    const ids = JSON.parse(localStorage.getItem(storageKey))
    if (Array.isArray(ids)) return new Set(ids.filter(id => typeof id === 'string'))
  } catch { /* A blocked or unreadable store has no usable entries. */ }
  return new Set()
}

function syncSaved(notify = false) {
  const saved = savedIds()
  document.querySelector('.nav-bookmark')?.classList.toggle('has-bookmarks', saved.size > 0)
  for (const button of document.querySelectorAll('.save-result[data-save]')) {
    const active = saved.has(button.dataset.save)
    button.setAttribute('aria-pressed', String(active))
    button.title = active ? 'Remove from reading list' : 'Save to reading list'
    const label = button.querySelector('span')
    if (label) {
      label.textContent = active ? 'Saved' : 'Save'
      const name = button.getAttribute('aria-label') || 'Save'
      button.setAttribute('aria-label', name.replace(/^Saved?\b/, label.textContent))
    }
  }
  if (notify) window.dispatchEvent(new CustomEvent(storageKey, { detail: [...saved] }))
}

function toggleSaved(id) {
  const saved = savedIds()
  const removed = saved.delete(id)
  if (!removed) saved.add(id)
  try {
    localStorage.setItem(storageKey, JSON.stringify([...saved]))
  } catch {
    announce('Couldn’t update your reading list. Check browser storage settings.')
    return
  }
  syncSaved(true)
  announce(removed ? 'Removed from reading list' : 'Saved to reading list')
}

syncSaved()
window.addEventListener('storage', event => {
  if (event.key === storageKey || event.key === null) syncSaved(true)
})
window.addEventListener('pageshow', event => {
  if (event.persisted) syncSaved(true)
})

async function copy(button) {
  const link = button.hasAttribute('data-copy-url')
  const text = link ? document.querySelector('link[rel=canonical]')?.href || location.href :
    document.querySelector(button.dataset.copy)?.textContent
  if (!text) return announce('Nothing to copy')
  try {
    await navigator.clipboard.writeText(text)
  } catch {
    const field = document.createElement('textarea')
    field.value = text
    field.readOnly = true
    field.style.cssText = 'position:fixed;top:0;left:-100vw;opacity:0'
    document.body.append(field)
    field.select()
    let copied = false
    try { copied = document.execCommand('copy') } catch { /* Clipboard unavailable. */ }
    field.remove()
    button.focus({ preventScroll: true })
    if (!copied) return announce('Clipboard unavailable. Please copy manually.')
  }
  announce(link ? 'Link copied' : 'Copied to clipboard')
}

const menuButton = document.querySelector('.mobile-toggle')
const menu = document.getElementById('mobile-nav')
function setMenu(open) {
  if (!menu || !menuButton) return
  menu.hidden = !open
  menuButton.setAttribute('aria-expanded', String(open))
  menuButton.setAttribute('aria-label', open ? 'Close menu' : 'Open menu')
}
menuButton?.addEventListener('click', () => setMenu(menu.hidden))
matchMedia('(max-width: 900px)').addEventListener('change', () => setMenu(false))
document.addEventListener('focusin', event => {
  if (menu && !menu.hidden && !event.target.closest('.masthead')) setMenu(false)
})
document.addEventListener('click', event => {
  const target = event.target
  if (menu && !menu.hidden && !menuButton.contains(target)) setMenu(false)
  const action = target.closest('[data-close], .save-result[data-save], [data-copy], [data-copy-url]')
  if (action?.hasAttribute('data-close')) action.closest('dialog')?.close()
  else if (action?.dataset.save) toggleSaved(action.dataset.save)
  else if (action) copy(action)
  if (target.matches('dialog[open]')) {
    const rect = target.getBoundingClientRect()
    if (event.clientX < rect.left || event.clientX > rect.right ||
        event.clientY < rect.top || event.clientY > rect.bottom) target.close()
  }
})

const fold = value => String(value ?? '').normalize('NFKD').toLowerCase()
  .replace(/\p{M}/gu, '').replaceAll('ł', 'l').replaceAll('ø', 'o')
  .replace(/[^\p{L}\p{N}]+/gu, ' ').trim()

let pending
function searchIndex() {
  pending ??= fetch('/search.json').then(response => {
    if (!response.ok) throw Error('Search index unavailable')
    return response.json()
  }).then(rows => rows.map(row => {
    const title = fold(row.title)
    const subject = fold([row.id, row.area, row.keywords].join(' '))
    return { row, title, subject, body: fold([row.summary, row.statusLabel].join(' ')), words: title.split(' ') }
  })).catch(error => {
    pending = null
    throw error
  })
  return pending
}

// Allow one insertion, deletion, substitution or transposition in a title word.
function closeWord(a, b) {
  if (Math.abs(a.length - b.length) > 1) return false
  let i = 0
  while (i < a.length && a[i] === b[i]) i++
  if (a.length !== b.length) {
    return a.length > b.length ? a.slice(i + 1) === b.slice(i) : a.slice(i) === b.slice(i + 1)
  }
  return a.slice(i + 1) === b.slice(i + 1) ||
    (a[i] === b[i + 1] && a[i + 1] === b[i] && a.slice(i + 2) === b.slice(i + 2))
}

function matches(entries, query) {
  if (!query) return entries
  const terms = query.split(' ')
  const scored = []
  for (const entry of entries) {
    const { title, subject, body, words } = entry
    let score = title === query ? 100 : title.startsWith(query) ? 60 : title.includes(query) ? 30 : 0
    for (const term of terms) {
      if (words.includes(term)) score += 12
      else if (title.includes(term)) score += 9
      else if (subject.includes(term)) score += 6
      else if (body.includes(term)) score += 3
      else if (term.length > 3 && words.some(word => closeWord(term, word))) score++
      else { score = 0; break }
    }
    if (score) scored.push({ row: entry.row, score })
  }
  return scored.sort((a, b) => b.score - a.score)
}

function mountSearch(panel) {
  const input = panel.querySelector('input')
  const list = panel.querySelector('.search-results')
  const status = panel.querySelector('.search-label')
  const full = panel.querySelector('.search-end a')
  const viewport = panel.querySelector('.search-window')
  let index
  let current = -1
  list.id = 'lab-search-options'
  list.setAttribute('role', 'listbox')
  list.setAttribute('aria-label', 'Results')
  input.setAttribute('role', 'combobox')
  input.setAttribute('aria-autocomplete', 'list')
  input.setAttribute('aria-controls', list.id)
  input.setAttribute('aria-expanded', 'false')

  function select(i, scroll = false) {
    const items = [...list.children]
    current = items.length ? (i + items.length) % items.length : -1
    items.forEach((item, n) => {
      item.classList.toggle('current', n === current)
      item.setAttribute('aria-selected', String(n === current))
    })
    if (current < 0) return input.removeAttribute('aria-activedescendant')
    input.setAttribute('aria-activedescendant', items[current].id)
    if (scroll) items[current].scrollIntoView({ block: 'nearest' })
  }

  function render() {
    const q = input.value.trim()
    full.href = q ? '/catalogue/?q=' + encodeURIComponent(q) : '/catalogue/'
    if (!index) return
    const hits = matches(index, fold(q))
    status.textContent = !q ? 'Explore the lab' : !hits.length ? 'No matches. Try another term.' :
      `${hits.length} ${hits.length === 1 ? 'match' : 'matches'}`
    list.replaceChildren(...hits.slice(0, 10).map(({ row }, i) => {
      const link = document.createElement('a')
      link.href = row.url
      link.id = `lab-hit-${i}`
      link.setAttribute('role', 'option')
      link.tabIndex = -1
      const meta = document.createElement('small')
      meta.textContent = [row.area, row.statusLabel].filter(Boolean).join(' · ')
      link.append(row.title, meta)
      link.addEventListener('pointerenter', () => select(i))
      return link
    }))
    input.setAttribute('aria-expanded', String(list.childElementCount > 0))
    viewport.scrollTop = 0
    select(0)
  }

  async function open() {
    if (!panel.open) {
      setMenu(false)
      input.value = ''
      panel.showModal()
    }
    input.focus()
    input.select()
    if (!index) {
      status.textContent = 'Loading research…'
      try { index = await searchIndex() }
      catch { status.textContent = 'Search unavailable. Try the full catalogue.' }
    }
    if (panel.open) render()
  }

  document.querySelectorAll('[data-open-search]').forEach(trigger => {
    trigger.addEventListener('click', event => {
      if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return
      event.preventDefault()
      open()
    })
  })
  input.addEventListener('input', render)
  input.addEventListener('keydown', event => {
    if (!event.isComposing && ['ArrowDown', 'ArrowUp'].includes(event.key)) {
      event.preventDefault()
      select(current + (event.key === 'ArrowDown' ? 1 : -1), true)
    }
  })
  panel.querySelector('form').addEventListener('submit', event => {
    if (list.children[current]) {
      event.preventDefault()
      list.children[current].click()
    }
  })
  document.addEventListener('keydown', event => {
    if (event.defaultPrevented || event.isComposing || event.altKey) return
    if (event.key === 'Escape') {
      if (panel.open) { event.preventDefault(); panel.close() }
      else if (menu && !menu.hidden) { setMenu(false); menuButton.focus() }
      return
    }
    const key = event.key.toLowerCase()
    const modified = event.metaKey || event.ctrlKey
    if (!(modified && key === 'k') && !(!modified && key === '/' &&
      !event.target.closest('input, textarea, select, [contenteditable]'))) return
    if (document.querySelector('dialog[open]') && !panel.open) return
    event.preventDefault()
    open()
  })
}

const search = document.querySelector('.search-panel')
if (search?.showModal) mountSearch(search)

// Old project-page URLs arrive with their original fragment after the redirect.
async function legacyResult() {
  const hash = location.hash
  const id = hash.slice(1)
  if (!id || document.getElementById(id)) return
  if (id === 'find-result' || id === 'research-results') {
    location.replace('/catalogue/' + location.search + (id === 'find-result' ? '#find' : ''))
    return
  }
  if (!/^[a-z0-9]+(?:-[a-z0-9]+)*$/.test(id)) return
  try {
    const index = await searchIndex()
    const path = `/results/${id}/`
    if (location.hash === hash && index.some(({ row }) => row.id === id && row.url === path)) {
      location.replace(path + location.search)
    }
  } catch { /* Leave the home page usable when the index is offline. */ }
}
if (location.pathname === '/') {
  legacyResult()
  window.addEventListener('hashchange', legacyResult)
}
