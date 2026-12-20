import { areaPath, date, escape as esc, icon, renderList, resultPath, saveButton, slug } from './html.mjs'

const tracks = [
  ['catalogue', 'Formal entries', 'Formal entry'],
  ['preprint', 'AI-reviewed preprints', 'AI-reviewed preprint'],
  ['archive', 'Archived manuscripts', 'Archived manuscript'],
]

function select(name, label, options, selected = '', statuses) {
  const option = ([value, text]) =>
    `<option value="${esc(value)}"${value === selected ? ' selected' : ''}>${esc(text)}</option>`
  return `<label class="catalogue-select">
    <span class="eyebrow">${label}</span>
    <select name="${name}" aria-label="${label}">
      ${renderList(options, option)}
      ${statuses ? `<optgroup label="Formal review status">${renderList(statuses, option)}</optgroup>` : ''}
    </select>
    ${icon('chevron', 16)}
  </label>`
}

function controls(corpus, area) {
  const fields = corpus.areas.map(name => [slug(name), name])
  const statuses = new Map(corpus.entries.filter(e => e.track === 'catalogue').map(e => [e.status, e.statusLabel]))
  return `<form class="catalogue-tools script-only" role="search" aria-label="Catalogue" autocomplete="off">
    <label class="catalogue-search">
      ${icon('search', 23)}
      <input id="find" name="q" aria-label="Search the catalogue" type="search" placeholder="Search by title, name or topic" spellcheck="false">
    </label>
    ${select('field', 'Field', [['', 'All fields'], ...fields], area ? slug(area) : '')}
    ${select('proof', 'Proof type', [
      ['', 'All proof types'], ['catalogue', 'Formal proofs in Lean'],
      ['preprint', 'AI-reviewed preprints'], ['archive', 'Archived manuscripts'],
    ], '', [...statuses])}
    ${select('sort', 'Sort by', [['impact', 'Impact'], ['newest', 'Newest'], ['title', 'Alphabetical']])}
  </form>`
}

function row(entry) {
  const { id, area, track, status, statusLabel, shortTitle, summary, title, essay } = entry
  // Include original titles and attributions even when the reader uses a shorter headline.
  const keywords = new Set([id, title, entry.problem, essay?.title, essay?.deck,
    ...entry.credits.map(c => c.name), ...entry.sources.map(s => s.title)])
  const scope = track === 'catalogue' ? entry.kind : entry.verification
  return `<li class="catalogue-item" data-id="${id}" data-field="${slug(area)}" data-track="${track}" data-status="${status}" data-keywords="${esc([...keywords].filter(Boolean).join(' '))}">
    <div class="catalogue-meta">
      <span class="eyebrow">${esc(area)}</span>
      <time datetime="${entry.date}">${date(entry.date)}</time>
    </div>
    <div class="catalogue-copy">
      <h2><a href="${resultPath(id)}">${esc(shortTitle)} ${icon('arrow', 20)}</a></h2>
      <p>${esc(summary)}</p>
      <p class="catalogue-scope">${esc(scope)}</p>
    </div>
    <span class="catalogue-status" title="${esc(entry.verification)}">${esc(statusLabel)}</span>
    ${saveButton(id, title, true)}
  </li>`
}

export function cataloguePage(corpus, area = null) {
  const entries = area ? corpus.entries.filter(e => e.area === area) : corpus.entries
  const total = `${entries.length} ${entries.length === 1 ? 'entry' : 'entries'}`
  const context = area
    ? `<a href="/catalogue/">${icon('left', 16)} Catalogue</a> / ${total}`
    : `${total} / ${corpus.areas.length} fields`
  const title = area ?? 'Catalogue'
  return {
    path: area ? areaPath(area) : '/catalogue/',
    title, className: 'catalogue', styles: ['catalogue'], scripts: ['catalogue'],
    description: `Browse ${total} ${area ? 'in ' + area : 'across ' + corpus.areas.length + ' fields of mathematics'}. Search formal proofs, preprints and archived manuscripts by topic and verification status.`,
    body: `<div class="wrap catalogue-index" data-area="${area ? slug(area) : ''}">
      <header class="catalogue-head">
        <div><div class="eyebrow catalogue-context">${context}</div><h1 class="page-title">${esc(title)}</h1></div>
        <dl class="catalogue-totals">${renderList(tracks, ([key, plural, singular]) => {
          const count = entries.filter(e => e.track === key).length
          return count ? `<div><dt>${count === 1 ? singular : plural}</dt><dd>${count}</dd></div>` : ''
        })}</dl>
      </header>
      ${controls(corpus, area)}
      <noscript><nav class="catalogue-fields" aria-label="Fields">
        <a href="/catalogue/">All fields</a>${renderList(corpus.areas, a => `<a href="${areaPath(a)}">${esc(a)}</a>`)}
      </nav></noscript>
      <div class="catalogue-bar">
        <span class="catalogue-count" role="status" aria-atomic="true">${total}</span>
        <button type="button" class="catalogue-saved script-only" aria-pressed="false">${icon('save', 16)} Saved <span></span></button>
        <button type="button" class="catalogue-clear" hidden>Clear filters ${icon('close', 14)}</button>
        <button type="button" class="catalogue-share" data-copy="#catalogue-url" hidden>${icon('link', 16)} Copy link</button>
        <span id="catalogue-url" hidden></span>
        <details class="catalogue-impact">
          <summary>How impact is ranked ${icon('chevron', 14)}</summary>
          <p>${esc(corpus.impactNote)}</p>
        </details>
      </div>
      <ol class="catalogue-list" role="list">${renderList(entries, row)}</ol>
      <div class="catalogue-empty" hidden>
        <h2></h2><p></p><button class="button primary" type="button"></button>
      </div>
    </div>`,
  }
}
