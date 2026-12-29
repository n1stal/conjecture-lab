import { areaPath, date, escape as esc, icon, renderList, resultPath, saveButton, slug } from './html.mjs'
import { fieldDrawing } from '../client/catalogue.mjs'
import { citationKeywords, citationPath, otherSources } from './reference-index.mjs'

const tracks = [
  ['catalogue', 'formal entries', 'formal entry'],
  ['preprint', 'AI‑reviewed preprints', 'AI‑reviewed preprint'],
  ['archive', 'archived manuscripts', 'archived manuscript'],
]

function engraving(area) {
  const name = slug(area)
  const paths = fieldDrawing(name)
  return `<svg class="catalogue-engraving" data-figure="${name}" viewBox="0 0 1120 1120" width="112" height="112" fill="none" aria-hidden="true">
    <g id="engraving-${name}" stroke="currentColor" stroke-linecap="round" stroke-linejoin="round">
      ${renderList(paths, (d, i) => `<path opacity="${[.36, .72, 1, .6, .82, 1][i]}"${i >= 3 ? ' class="engraving-dots"' : ''} d="${d}"/>`)}
    </g>
  </svg>`
}

// A ring of ellipses, each turning as it travels around the centre. The
// enlarged field studies reuse the actual paths from the contents below.
function frontispiece(areas) {
  const petals = areas.length, steps = 13
  const ellipses = Array.from({ length: steps }, (_, i) => {
    const angle = 360 * i / (steps * petals)
    const tilt = 27 * Math.sin(2 * Math.PI * i / steps)
    return `<ellipse rx="64" ry="30" transform="rotate(${angle.toFixed(2)}) translate(60 0) rotate(${tilt.toFixed(2)})"/>`
  })
  return `<svg class="catalogue-plate" viewBox="0 0 1120 1120" width="280" height="280" fill="none" aria-hidden="true">
    <defs><g id="catalogue-petal">${ellipses.join('')}</g></defs>
    <g data-preview="" class="is-shown" transform="translate(560 560) scale(4)" stroke="currentColor" stroke-width=".76">
      ${Array.from({ length: petals }, (_, i) => `<use href="#catalogue-petal" transform="rotate(${360 * i / petals})"/>`).join('')}
    </g>
    ${renderList(areas, area => `<use data-preview="${slug(area)}" href="#engraving-${slug(area)}"/>`)}
  </svg>`
}

function cover({ areas }, entries, area) {
  const totals = tracks.map(([key, plural, singular]) => {
    const n = entries.filter(e => e.track === key).length
    return n ? `${n}\u00a0${n === 1 ? singular : plural}` : ''
  }).filter(Boolean)
  return `<header class="catalogue-head">
    ${area ? `<a class="catalogue-context eyebrow" href="/catalogue/">${icon('left', 15)} Catalogue</a>` : ''}
    ${area ? engraving(area) : frontispiece(areas)}
    <h1 class="page-title">${esc(area ?? 'Catalogue')}</h1>
    <p class="catalogue-totals">${esc(new Intl.ListFormat('en').format(totals))}</p>
    <div class="catalogue-actions">
      ${area ? '' : `<a href="#entries" class="catalogue-jump eyebrow">Browse entries ${icon('down', 15)}</a>`}
      <a href="${citationPath}" class="catalogue-jump eyebrow">Citations ${icon('arrow', 15)}</a>
    </div>
  </header>`
}

function contents({ areas }, entries) {
  return `<nav class="catalogue-fields" aria-label="Fields">
    ${renderList(areas, name => {
      const n = entries.filter(e => e.area === name).length
      return `<a class="catalogue-field" href="${areaPath(name)}" data-filter="${slug(name)}">
        ${engraving(name)}
        <span class="field-name">${esc(name)}</span>
        <span class="field-count" aria-hidden="true">${n}</span>
        ${icon('arrow', 18)}${icon('close', 18)}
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
  const essays = corpus.entries.filter(e => e.essay && (!area || e.area === area)).length
  const statuses = new Map(corpus.entries.filter(e => e.track === 'catalogue').map(e => [e.status, e.statusLabel]))
  return `<div class="catalogue-dock" id="entries">
    <form class="catalogue-tools script-only" role="search" aria-label="Catalogue" autocomplete="off">
      <div class="catalogue-search">
        ${icon('search', 19)}
        <input id="find" name="q" aria-label="Search the catalogue" type="search" placeholder="Search by topic, name or theorem" spellcheck="false">
        <button type="button" class="catalogue-erase" aria-label="Clear search" hidden>${icon('close',17)}</button>
      </div>
      ${select('field', 'Field', [['', 'All fields'], ...fields], area ? slug(area) : '')}
      ${select('proof', 'Proof type', [
        ['', 'All proof types'], ['catalogue', 'Formal proofs in Lean'],
        ['preprint', 'AI-reviewed preprints'], ['archive', 'Archived manuscripts'],
      ], '', [...statuses])}
      ${select('sort', 'Sort by', [['impact', 'Impact'], ['cited', 'Most cited'], ['newest', 'Newest'], ['title', 'Title A–Z']])}
    </form>
    <div class="catalogue-bar">
      <span class="catalogue-count" role="status" aria-atomic="true">${total}</span>
      ${essays ? `<button type="button" class="catalogue-essays script-only" aria-pressed="false" title="Use the introductory titles and summaries">${icon('book', 17)} Reader view</button>` : ''}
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

function citationSource(url) {
  const { hostname, pathname } = new URL(url)
  if (hostname === 'mathworld.wolfram.com') return 'MathWorld'
  if (hostname === 'github.com') return 'GitHub'
  if (hostname.endsWith('.github.io')) return 'GitHub Pages'
  if (hostname === 'hexagonmath.org') return 'Hexagon'
  if (hostname === 'airr.science') return 'AIRR'
  if (hostname === 'aixiv.online') return 'aiXiv'
  if (hostname === 'arxiv.org') return 'arXiv'
  if (hostname === 'zenodo.org' || (hostname === 'doi.org' && pathname.startsWith('/10.5281/zenodo.'))) return 'Zenodo'
  return hostname.replace(/^www\./, '')
}

function badges(entry) {
  const { id, shortTitle, links, citations, statusLabel } = entry
  const other = otherSources(entry).length
  if (!links.registry && !links.aixiv && !citations.length && !other) return ''
  const external = (url, label, title = shortTitle) =>
    `<a href="${esc(url)}" title="${esc(title)}" aria-label="${esc(label)} · ${esc(title)}">${esc(label)}${icon('external', 13)}</a>`
  const count = citations.length === 1 ? '1 citation' : `${citations.length} citations`
  const hosts = citations.map(c => citationSource(c.url))
  const source = (c, i) => {
    const name = hosts[i]
    const number = hosts.slice(0, i + 1).filter(h => h === name).length
    return external(c.url, hosts.indexOf(name) === hosts.lastIndexOf(name) ? name : `${name} ${number}`, c.title)
  }
  return `<div class="catalogue-badges">
    ${links.registry ? external(links.registry, statusLabel) : ''}
    ${links.aixiv ? external(links.aixiv, 'aiXiv') : ''}
    ${citations.length ? `<div class="catalogue-citations">
      <a href="${resultPath(id)}#citations" aria-label="${count} received · ${esc(shortTitle)}">${count}</a>
      ${renderList(citations, source)}
    </div>` : ''}
    ${other ? `<span class="catalogue-mentions"><a href="${resultPath(id)}#mentions">${other} ${other === 1 ? 'mention' : 'mentions'}${icon('arrow', 13)}</a></span>` : ''}
  </div>`
}

function row(entry, inField) {
  const { id, area, track, status, statusLabel, shortTitle, summary, title, essay } = entry
  // Index the original title and attributions even when a shorter headline is shown.
  const keywords = new Set([id, title, area, entry.problem, entry.kind, entry.citationKey, entry.registration?.id,
    entry.links.aixiv, entry.citations.length && 'citations cited by',
    ...citationKeywords(entry), ...entry.theorems, ...entry.credits.map(c => c.name),
    ...entry.sources.map(s => s.title || s.location)])
  let scope
  if (track === 'catalogue' && /partial|research progress|remains open|priority unconfirmed/i.test(entry.kind)) scope = entry.kind
  if (track === 'archive' && /under audit/i.test(entry.verification)) scope = entry.verification
  const introduction = essay ? ` data-essay="${esc(essay.title)}" data-deck="${esc(essay.deck)}"` : ''
  return `<li class="catalogue-item" data-id="${id}" data-citations="${entry.citations.length}" data-field="${slug(area)}" data-track="${track}" data-status="${status}"${introduction} data-keywords="${esc([...keywords].filter(Boolean).join(' '))}">
    <div class="catalogue-meta">
      ${inField ? '<span aria-hidden="true" class="catalogue-number"></span>' : `<a href="${areaPath(area)}">${esc(area)}</a>`}
      <time datetime="${entry.date}">${date(entry.date)}</time>
    </div>
    <div class="catalogue-copy">
      <h2><a href="${resultPath(id)}"><span>${esc(shortTitle)}</span></a></h2>
      <p class="catalogue-abstract">${esc(summary)}</p>
      ${scope ? `<p class="catalogue-scope">${esc(scope)}</p>` : ''}
      ${badges(entry)}
    </div>
    <div class="catalogue-evidence">
      <a class="catalogue-status" href="${resultPath(id)}#verification" title="${esc(entry.verification)}">${entry.links.registry ? 'Proof details' : esc(statusLabel)}</a>
      ${materials(entry)}
    </div>
    ${saveButton(id, title, true)}
  </li>`
}

export function cataloguePage(corpus, area = null) {
  const entries = area ? corpus.entries.filter(e => e.area === area) : corpus.entries
  const total = `${entries.length} ${entries.length === 1 ? 'entry' : 'entries'}`
  const title = area ?? 'Catalogue'
  const heading = cover(corpus, entries, area)
  return {
    path: area ? areaPath(area) : '/catalogue/',
    title, className: 'catalogue', styles: ['catalogue'], scripts: ['catalogue'],
    description: `Browse ${total} ${area ? 'in ' + area : 'across ' + corpus.areas.length + ' fields of mathematics'}. Search formal proofs, preprints and archived manuscripts by topic and verification status.`,
    body: `<div class="catalogue-index${area ? ' catalogue-subject wrap' : ''}" data-area="${area ? slug(area) : ''}">
      ${area ? `${heading}
        <noscript><nav class="catalogue-plain" aria-label="Fields">
          ${renderList(corpus.areas, name => `<a href="${areaPath(name)}">${esc(name)}</a>`)}
        </nav></noscript>` : `<div class="catalogue-opening">${heading}${contents(corpus, entries)}</div>`}
      <div class="catalogue-records${area ? '' : ' wrap'}">
        ${controls(corpus, area, total)}
        <ol class="catalogue-list" role="list">${renderList(entries, entry => row(entry, Boolean(area)))}</ol>
        <div class="catalogue-empty" hidden>
          <h2></h2><p></p><button class="button primary" type="button"></button>
        </div>
      </div>
    </div>`,
  }
}
