export const origin = 'https://conjectures.nist.al'
export const repo = 'https://github.com/n1stal/conjecture-lab'
export const escape = value => String(value ?? '').replace(/[&<>"']/g, c => ({
  '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;',
})[c])
export const paragraphs = text => text.split(/\n\n+/).map(p => `<p>${escape(p)}</p>`).join('')
export const resultPath = id => `/results/${id}/`
export const slug = s => s.toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '')
export const areaPath = area => `/fields/${slug(area)}/`
export const date = d => new Date(d + 'T12:00Z').toLocaleDateString('en-GB',
  { month: 'short', day: 'numeric', year: 'numeric', timeZone: 'UTC' })
export const numeral = n => String(n).padStart(2, '0')
export const renderList = (items, render) => items.map(render).join('')
export const jsonLd = data => `<script type="application/ld+json">${JSON.stringify(data).replaceAll('<', '\\u003c')}</script>`

const symbols = {
  arrow: '<path d="M3 12h17M13 5l7 7-7 7"/>',
  left: '<path d="M21 12H4m7-7-7 7 7 7"/>',
  next: '<path d="m9 6 6 6-6 6"/>',
  down: '<path d="M12 3v17m-7-7 7 7 7-7"/>',
  up: '<path d="M12 21V4m7 7-7-7-7 7"/>',
  external: '<path d="M5 19 19 5M6 5h13v13"/>',
  chevron: '<path d="m6 9 6 6 6-6"/>',
  search: '<circle cx="10.5" cy="10.5" r="7"/><path d="m16 16 5.3 5.3"/>',
  close: '<path d="m5 5 14 14m0-14L5 19"/>',
  menu: '<path d="M2 8h20M2 16h20"/>',
  save: '<path d="M5 3.5Q5 3 6 3h12q1 0 1 1v17l-7-5-7 5z"/>',
  copy: '<rect x="8" y="8" width="13" height="13" rx="1.5"/><path d="M16 5V3H3v13h2"/>',
  link: '<path d="m10 13.5 4-4M7.5 10 5 12.5a4.65 4.65 0 1 0 6.5 6.5l2.5-2.5m2.5-2.5 2.5-2.5A4.65 4.65 0 1 0 12.5 5L10 7.5"/>',
  check: '<path d="M4 13l5 5 11-12"/>',
  play: '<path d="M6 3.5 21 12 6 20.5z" fill="currentColor" stroke="none"/>',
  pause: '<path d="M7.5 4v16m9-16v16" stroke-width="3"/>',
  pdf: '<path d="M5 2.5h9l5 5v14H5zM14 3v5h5m-11 5h8m-8 4h6"/>',
  download: '<path d="M12 3v12m-5-5 5 5 5-5m-14 6v4h18v-4"/>',
  expand: '<path d="M4 9V4h5m6 0h5v5m0 6v5h-5m-6 0H4v-5"/>',
  list: '<path d="M8 5h13M8 12h13M8 19h13M3 5h1M3 12h1m0 7H3"/>',
  book: '<path d="M12 6Q8 3 2 4v14q5-1 10 2 5-3 10-2V4q-6-1-10 2Zm0 0v14"/>',
  plus: '<path d="M4 12h16M12 4v16"/>',
  layers:'<path d="m12 3 10 5-10 5L2 8zm-10 9 10 5 10-5M2 16l10 5 10-5"/>',
  git:'<path stroke="none" fill="currentColor" d="M12 1C5.92 1 1 5.92 1 12c0 4.86 3.15 8.98 7.52 10.44.55.1.75-.24.75-.53v-2.06c-3.06.66-3.7-1.3-3.7-1.3-.5-1.27-1.22-1.61-1.22-1.61-1-.68.08-.67.08-.67 1.1.08 1.68 1.13 1.68 1.13.98 1.68 2.57 1.2 3.2.92.1-.71.39-1.2.7-1.48-2.44-.28-5.01-1.22-5.01-5.44 0-1.2.43-2.2 1.13-2.97-.11-.28-.48-1.4.11-2.91 0 0 .93-.3 3.03 1.13a10.5 10.5 0 0 1 5.51 0c2.1-1.43 3.02-1.13 3.02-1.13.6 1.51.23 2.63.12 2.91.7.78 1.13 1.77 1.13 2.97 0 4.23-2.57 5.15-5.03 5.43.4.35.75 1.02.75 2.06v3.02c0 .3.2.64.76.53A11.02 11.02 0 0 0 23 12C23 5.92 18.08 1 12 1Z"/>',
}
export function icon(name, size = 18) {
  if (!symbols[name]) throw Error(`Unknown icon ${name}`)
  return `<svg aria-hidden="true" class="icon icon-${name}" width="${size}" height="${size}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-linecap="round" stroke-linejoin="round" stroke-width="1.6">${symbols[name]}</svg>`
}

export const mark = `<svg xmlns="http://www.w3.org/2000/svg" class="lab-mark" aria-hidden="true" width="40" height="40" viewBox="-21 -21 42 42" fill="none" stroke="currentColor" stroke-width="1.6">${
  Array.from({ length: 8 }, (_, i) => `<ellipse rx="8.1" ry="19" transform="rotate(${i * 22.5})"/>`).join('')
}</svg>`

export function link(url, label, arrow = 'external', cls = 'inline-link') {
  if (!url) return ''
  if (!/^(https?:\/\/|\/(?!\/)|#)/.test(url)) throw Error(`Invalid link ${url}`)
  return `<a class="${cls}" href="${escape(url)}">${escape(label)}${arrow ? icon(arrow, arrow === 'external' ? 14 : 18) : ''}</a>`
}

export function saveButton(id, title, compact = false) {
  return `<button type="button" class="save-result script-only${compact ? ' compact' : ''}" data-save="${id}" aria-pressed="false" aria-label="Save ${escape(title)}" title="Save to reading list">${icon('save', 18)}${compact ? '' : '<span>Save</span>'}</button>`
}
export const sectionHead = (title, href, label) => `<div class="section-head"><h2>${escape(title)}</h2>${href ? link(href, label, 'arrow', 'text-link') : ''}</div>`
export const readingTime = (text) => Math.max(1, Math.ceil(text.trim().split(/\s+/).length / 200))
