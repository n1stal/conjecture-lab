import { areaPath, date, escape as esc, icon, renderList, resultPath, saveButton, slug } from './html.mjs'
import { fieldDrawing } from '../client/catalogue.mjs'

const tracks = [
  ['catalogue', 'Formal entries', 'Formal entry'],
  ['preprint', 'AI-reviewed preprints', 'AI-reviewed preprint'],
  ['archive', 'Archived manuscripts', 'Archived manuscript'],
]

function engraving(area) {
  const name = slug(area)
  const paths = fieldDrawing(name)
  return `<svg class="catalogue-engraving" data-figure="${name}" viewBox="0 0 1120 1120" width="112" height="112" fill="none" aria-hidden="true">
    <defs><linearGradient id="metal-${name}" x1="140" y1="50" x2="915" y2="1040" gradientUnits="userSpaceOnUse">
      <stop stop-color="#fff3d3"/><stop offset=".44" stop-color="#ebc28f"/><stop offset="1" stop-color="#b07949"/>
    </linearGradient></defs>
    <g stroke="url(#metal-${name})" stroke-linecap="round" stroke-linejoin="round">
      ${renderList(paths, (d, i) => `<path opacity="${[.35, .72, 1, .6, .9, 1][i]}" stroke-width="${[8, 9, 10, 23, 28, 33][i]}" d="${d}"/>`)}
    </g>
  </svg>`
}

function header(corpus, entries, area) {
  const totals = `<dl class="catalogue-totals">${renderList(tracks, ([key, plural, singular]) => {
    const n = entries.filter(e => e.track === key).length
    return n ? `<div><dt>${n === 1 ? singular : plural}</dt><dd>${n}</dd></div>` : ''
  })}</dl>`
  if (area) return `<header class="catalogue-head catalogue-subject">
    <div><a class="catalogue-context eyebrow" href="/catalogue/">${icon('left', 16)} Catalogue</a>
      <h1 class="page-title">${esc(area)}</h1>${totals}</div>
    ${engraving(area)}
  </header>
  <noscript><nav class="catalogue-fields catalogue-plain" aria-label="Fields">
    ${renderList(corpus.areas, name => `<a href="${areaPath(name)}">${esc(name)}</a>`)}
  </nav></noscript>`

  return `<header class="catalogue-head">
    <h1 class="page-title">Catalogue</h1>
    ${totals}
  </header>
  <nav class="catalogue-fields" aria-label="Fields">
    ${renderList(corpus.areas, name => {
      const n = entries.filter(e => e.area === name).length
      return `<a class="catalogue-field" href="${areaPath(name)}" data-filter="${slug(name)}">
        ${engraving(name)}
        <span class="field-name">${esc(name)}</span>
        <span class="field-count" aria-hidden="true">${n}</span>
      </a>`
    })}
  </nav>`
}

function select(name, label, options, selected = '', statuses) {
  const option = ([value, text]) =>
    `<option value="${esc(value)}"${value === selected ? ' selected' : ''}>${esc(text)}</option>`
  return `<label class="catalogue-select">
    <span class="eyebrow">${label}</span>
    <span class="catalogue-choice" aria-hidden="true">${esc(options.find(([value]) => value === selected)?.[1] ?? options[0][1])}</span>
    <select name="${name}" aria-label="${label}">
      ${renderList(options, option)}
      ${statuses ? `<optgroup label="Formal review status">${renderList(statuses, option)}</optgroup>` : ''}
    </select>
    ${icon('chevron', 16)}
  </label>`
}

function controls(corpus, area, total) {
  const fields = corpus.areas.map(name => [slug(name), name])
  const statuses = new Map(corpus.entries.filter(e => e.track === 'catalogue').map(e => [e.status, e.statusLabel]))
  return `<div class="catalogue-dock">
    <form class="catalogue-tools script-only" role="search" aria-label="Catalogue" autocomplete="off">
      <div class="catalogue-search">
        ${icon('search', 22)}
        <input id="find" name="q" aria-label="Search the catalogue" type="search" placeholder="Search by topic, name or theorem" spellcheck="false">
        <button type="button" class="catalogue-erase" aria-label="Clear search" hidden>${icon('close',17)}</button>
      </div>
      ${select('field', 'Field', [['', 'All fields'], ...fields], area ? slug(area) : '')}
      ${select('proof', 'Proof type', [
        ['', 'All proof types'], ['catalogue', 'Formal proofs in Lean'],
        ['preprint', 'AI-reviewed preprints'], ['archive', 'Archived manuscripts'],
      ], '', [...statuses])}
      ${select('sort', 'Sort by', [['impact', 'Impact'], ['newest', 'Newest'], ['title', 'Title A–Z']])}
    </form>
    <div class="catalogue-bar">
      <span class="catalogue-count" role="status" aria-atomic="true">${total}</span>
      <button type="button" class="catalogue-saved script-only" aria-pressed="false" title="Show saved entries">${icon('save', 16)} Saved <span></span></button>
      <button type="button" class="catalogue-density script-only" aria-pressed="false" title="Toggle compact list">${icon('list', 17)} Compact</button>
      <button type="button" class="catalogue-clear" hidden>Clear filters ${icon('close', 14)}</button>
      <button type="button" class="catalogue-share" data-copy="#catalogue-url" title="Copy link" hidden>${icon('link', 16)} Copy link</button>
      <span id="catalogue-url" hidden></span>
      <details class="catalogue-impact">
        <summary aria-label="How impact is ranked">How impact is ranked ${icon('chevron', 14)}</summary>
        <p>${esc(corpus.impactNote)}</p>
      </details>
    </div>
  </div>`
}

function materials({ links, shortTitle }) {
  // Always keep both the article and the exact evidence within reach.
  const document = /\/audit\.md$/i.test(links.proof) ? 'Audit' : /\/readme\.md$/i.test(links.proof) ? 'Notes' : 'Proof'
  const primary = links.pdf ? [links.pdf, 'PDF'] : [links.proof, document]
  const secondary = links.lean ? [links.lean, 'Lean'] : [links.tex, 'LaTeX']
  return `<div class="catalogue-materials">${renderList([primary, secondary], ([url, text]) =>
    url ? `<a href="${esc(url)}" aria-label="${text} · ${esc(shortTitle)}">${text} ${icon('external', 13)}</a>` : '')}</div>`
}

function row(entry) {
  const { id, area, track, status, statusLabel, shortTitle, summary, title, essay } = entry
  // Index the original title and attributions even when a shorter headline is shown.
  const keywords = new Set([id, title, entry.problem, entry.kind, entry.citationKey, entry.registration?.id,
    essay?.title, essay?.deck, ...entry.theorems, ...entry.credits.map(c => c.name),
    ...entry.sources.map(s => s.title || s.location)])
  let scope
  if (track === 'catalogue' && /partial|research progress|remains open|priority unconfirmed/i.test(entry.kind)) scope = entry.kind
  if (track === 'archive' && /under audit/i.test(entry.verification)) scope = entry.verification
  return `<li class="catalogue-item" data-id="${id}" data-field="${slug(area)}" data-track="${track}" data-status="${status}" data-keywords="${esc([...keywords].filter(Boolean).join(' '))}">
    <div class="catalogue-meta">
      <a href="${areaPath(area)}">${esc(area)}</a>
      <time datetime="${entry.date}">${date(entry.date)}</time>
    </div>
    <div class="catalogue-copy">
      <h2><a href="${resultPath(id)}"><span>${esc(shortTitle)}</span> ${icon('arrow', 19)}</a></h2>
      <p class="catalogue-abstract">${esc(summary)}</p>
      ${scope ? `<p class="catalogue-scope">${esc(scope)}</p>` : ''}
    </div>
    <div class="catalogue-evidence">
      <a class="catalogue-status" href="${resultPath(id)}#verification" title="${esc(entry.verification)}">${esc(statusLabel)}</a>
      ${materials(entry)}
    </div>
    ${saveButton(id, title, true)}
  </li>`
}

export function cataloguePage(corpus, area = null) {
  const entries = area ? corpus.entries.filter(e => e.area === area) : corpus.entries
  const total = `${entries.length} ${entries.length === 1 ? 'entry' : 'entries'}`
  const title = area ?? 'Catalogue'
  return {
    path: area ? areaPath(area) : '/catalogue/',
    title, className: 'catalogue', styles: ['catalogue'], scripts: ['catalogue'],
    description: `Browse ${total} ${area ? 'in ' + area : 'across ' + corpus.areas.length + ' fields of mathematics'}. Search formal proofs, preprints and archived manuscripts by topic and verification status.`,
    body: `<div class="wrap catalogue-index" data-area="${area ? slug(area) : ''}">
      ${header(corpus, entries, area)}
      ${controls(corpus, area, total)}
      <ol class="catalogue-list" role="list">${renderList(entries, row)}</ol>
      <div class="catalogue-empty" hidden>
        <h2></h2><p></p><button class="button primary" type="button"></button>
      </div>
    </div>`,
  }
}
