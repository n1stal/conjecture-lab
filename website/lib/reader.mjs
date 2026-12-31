import { areaPath, date, escape as esc, icon, link, numeral, origin, paragraphs, renderList,
  resultPath, saveButton } from './html.mjs'
import { figureIds, renderFigure } from '../figures/index.mjs'
import { bellId } from '../figures/models.mjs'
import { path as gamePath } from '../visual/page.mjs'
import { guideIndex, readingRoom } from './guide.mjs'
import { citationPath, otherSources, sourceLabels } from './reference-index.mjs'

const links = items => `<div class="reader-links">${renderList(items, ([url, label]) => link(url, label))}</div>`
const section = (id, label, content, type = 'record') => ({ id, label, content, type })
const copy = (attribute, label, symbol) =>
  `<button type="button" class="reader-copy script-only" ${attribute} title="${label}">${icon(symbol, 17)}${label}</button>`

// Only lift explicit, unambiguous script notation in the supplied text.
// Retain the source delimiters so the exact statement survives copying.
function prose(text) {
  const marker = token => `<span class="reader-marker" aria-hidden="true">${token}</span>`
  return paragraphs(text)
    .replace(/([_^])(\{[-−+a-zA-Z0-9/(),]+\}|\([-−+a-zA-Z0-9/]+\)|[a-zA-Z]|\d+)/g,
      (_, op, token) => {
        const tag = op === '_' ? 'sub' : 'sup'
        const group = token.startsWith('{') || token.startsWith('(')
        const open = group ? token[0] : ''
        const value = group ? token.slice(1, -1) : token
        return `<${tag}>${marker(op + open)}${value}${group ? marker(token.at(-1)) : ''}</${tag}>`
      })
    .replace(/\b([A-Za-z]|\d{1,4}) (?:×|≥|≤|≈|=|&lt;|&gt;) ([A-Za-z]|\d{1,4})\b/g,
      expression => `<span class="reader-term">${expression}</span>`)
}

// Each field gets an ornamental plate. A family of elliptical cross sections
// twists around a deformed circle. The SVG is complete without JS or WebGL.
// half turns, radial wave, height, major and minor radii, camera pose
const plates = {
  Algebra:              [3, .15, .18, .73, .22, [.30, .28, -.48]],
  Analysis:             [1, .04, .17, .81, .21, [.50,-.40, -.78]],
  Combinatorics:        [6, .14, .12, .58, .19, [.34, .52, -.37]],
  'Dynamical systems':  [5, .04, .18, .75, .16, [.54, .25,  .23]],
  Geometry:             [2, .02, .18, .72, .29, [.64, .41,  .42]],
  'Graph theory':       [4, .07, .07, .72, .24, [.65, .31, -.67]],
  'Number theory':      [7, .11, .08, .56, .16, [.34, .32, -.15]],
  'Quantum information':[3, .04, .16, .68, .19, [.58, .25, -.54]],
}
const plateCache = new Map()

function engraving(area) {
  if (plateCache.has(area)) return plateCache.get(area)
  const [turns, wave, height, major, minor, [pitch, yaw, roll]] = plates[area] ?? plates.Geometry
  const { cos, sin, hypot } = Math
  function rotate(x, y, z) {
    const v = y * cos(pitch) - z * sin(pitch), w = y * sin(pitch) + z * cos(pitch)
    const u = x * cos(yaw) + w * sin(yaw)
    return [u * cos(roll) - v * sin(roll), u * sin(roll) + v * cos(roll), w * cos(yaw) - x * sin(yaw)]
  }
  const light = ([x, y, z]) => -.74 * x - .85 * y + .30 * z
  const rings = []
  let maxX = 0, maxY = 0
  const count = 192 + 6 * turns
  for (let i = 0; i < count; i++) {
    const t = 2 * Math.PI * i / count, phase = t * turns
    const radius = 1 + wave * cos(phase)
    const [x, y, depth] = rotate(radius * cos(t), radius * sin(t), height * sin(phase))
    const a = rotate(cos(t) * cos(phase / 2), sin(t) * cos(phase / 2), sin(phase / 2))
    const b = rotate(-cos(t) * sin(phase / 2), -sin(t) * sin(phase / 2), cos(phase / 2))
    // Orient the gradient towards the key light without changing the ellipse.
    const angle = Math.atan2(major * light(a), minor * light(b))
    const u = a.map((q, j) => major * q * cos(angle) - minor * b[j] * sin(angle))
    const v = a.map((q, j) => major * q * sin(angle) + minor * b[j] * cos(angle))
    maxX = Math.max(maxX, Math.abs(x) + hypot(u[0], v[0]))
    maxY = Math.max(maxY, Math.abs(y) + hypot(u[1], v[1]))
    rings.push({ depth, matrix: [u[0], u[1], v[0], v[1], x, y], z: [u[2], v[2], depth] })
  }
  const scale = Math.min(245 / maxX, 210 / maxY)
  const format = values => values.map(v => Math.round(v * scale * 100) / 100).join(' ')
  rings.sort((a, b) => a.depth - b.depth)
  const svg = `<svg class="reader-engraving" viewBox="-270 -230 540 460" aria-hidden="true" focusable="false">
    <defs>
      <linearGradient id="plate-rim" x1="0" y1="0" x2="0" y2="1">
        <stop stop-color="#98a9ba"/><stop offset=".18" stop-color="#2e5692"/>
        <stop offset=".42" stop-color="#a8bdd9"/><stop offset=".67" stop-color="#496baa"/>
        <stop offset=".84" stop-color="#143573"/><stop offset="1" stop-color="#131f3e"/>
      </linearGradient>
      <linearGradient id="plate-body" x1="0" y1="0" x2=".12" y2="1">
        <stop stop-color="#f3f1ea"/><stop offset=".58" stop-color="#f9f8f3"/><stop offset="1" stop-color="#bed2e3"/>
      </linearGradient>
    </defs>
    <g fill="url(#plate-body)" fill-opacity=".64" stroke="url(#plate-rim)">
      ${renderList(rings, ({ depth, matrix, z }) => {
        const opacity = Math.max(.25, Math.min(1, .75 + depth * .37))
        return `<circle r="1" transform="matrix(${format(matrix)})" data-z="${format(z)}" stroke-opacity="${opacity.toFixed(2)}"/>`
      })}
    </g>
  </svg>`
  plateCache.set(area, svg)
  return svg
}

function primarySource({ pdf, proof, lean, source }) {
  if (pdf) return { url: pdf, title: 'Read paper', short: 'PDF', symbol: 'pdf' }
  if (proof) return { url: proof, title: 'Proof record', short: 'Proof', symbol: 'external' }
  if (lean) return { url: lean, title: 'Lean source', short: 'Lean', symbol: 'external' }
  return { url: source, title: 'View source', short: 'Source', symbol: 'external' }
}

function tools(entry) {
  const { pdf, proof, lean, tex } = entry.links
  return `<aside class="reader-tools" aria-label="Article tools">
    <div class="reader-files">
      <p class="eyebrow">Research files</p>
      ${link(pdf, 'Paper PDF', 'external')}
      ${link(lean, 'Lean source')}
      ${link(tex, 'LaTeX source')}
      ${link(proof, entry.track === 'preprint' ? 'Release notes' : 'Proof record')}
    </div>
    <div class="reader-actions">
      ${saveButton(entry.id, entry.title)}
      ${link('#cite', 'Cite', 'down', 'reader-cite-link')}
      ${copy('data-copy-url', 'Copy link', 'link')}
    </div>
    <div class="reader-scale script-only" role="group" aria-label="Article text size">
      <button type="button" data-scale="-1" aria-label="A− Decrease text size" title="Decrease text size">A<span>−</span></button>
      <button type="button" data-scale="0" aria-label="Reset text size, 100%" title="Reset text size">100%</button>
      <button type="button" data-scale="1" aria-label="A+ Increase text size" title="Increase text size">A<span>+</span></button>
    </div>
  </aside>`
}

function contents(sections, source) {
  const list = `<ol>${renderList(sections, (s, i) => `<li>
    <a href="#${s.id}" data-chapter="${s.id}"><span aria-hidden="true">${numeral(i + 1)}</span>${esc(s.label)}</a>
  </li>`)}</ol>`
  const start = link('#top', 'Back to top', 'up', 'reader-back')
  return `<nav class="reader-toc" aria-label="In this article">
    <div class="reader-toc-desktop"><p class="eyebrow">In this article</p>${list}${start}</div>
    <details class="reader-toc-mobile">
      <summary>${icon('list', 17)} <span data-current-chapter>In this article</span>${icon('chevron', 14)}</summary>
      <div class="reader-chapters">${list}${start}</div>
    </details>
    ${link(source.url, source.short, 'external', 'reader-shortcut')}
  </nav>`
}

function declarations(theorems) {
  if (!theorems.length) return ''
  return `<details class="reader-declarations">
    <summary>Lean declarations (${theorems.length})</summary>
    <ul>${renderList(theorems, t => `<li><code>${esc(t)}</code></li>`)}</ul>
  </details>`
}

function outline(entry) {
  const { contents, links: { pdf } } = entry
  const pages = contents.pages === 1 ? '1 page' : `${contents.pages} pages`
  return `<div class="paper-contents">
    <p>${link(pdf,'Open the PDF','pdf')} <span>${pages}</span></p>
    <ol>${renderList(contents.sections, ({ title, page }) => `<li>
      <a href="${esc(pdf)}#page=${page}">
        <span>${esc(title)}</span>
        <span class="paper-dots"></span>
        <span class="paper-number">p. ${page}</span>
      </a>
    </li>`)}</ol>
    ${entry.editionNote ? `<p class="paper-note">${esc(entry.editionNote)}</p>` : ''}
  </div>`
}

function evidence(entry) {
  const { registration, preflight, track, links: urls } = entry
  const preprint = track === 'preprint'
  const limitations = preprint ? '' :
    '<p>Machine checks and registry listings do not establish priority or human peer review.</p>'
  const resources = [
    ['Paper', [[urls.pdf, 'PDF'], [urls.tex, 'LaTeX'], [urls.aixiv, 'aiXiv']]],
    [preprint ? 'Materials' : 'Proof', [
      [urls.proof, preprint ? 'Release notes' : 'Written proof or audit'],
      [urls.lean, 'Lean source'], [urls.catalogue, 'Catalogue record'],
    ]],
    ['Checks', [
      [urls.check, preprint ? 'Supporting files' : 'Verification record'],
      [preflight && preflight !== urls.check && preflight, 'Hosted check'],
      [registration?.data, 'Palomar data'],
    ]],
    ['Source revision', [[urls.source, entry.commit]]],
  ]
  const relatedDocuments = entry.companions.length ? `
    <h3>Companion papers</h3>
    <ul class="reader-list">${renderList(entry.companions, c =>
      `<li>${esc(c.title)}${links([[c.pdf, 'PDF'], [c.tex, 'LaTeX']])}</li>`)}</ul>` : ''
  return `<div class="reader-evidence">
    <p>${esc(entry.verification)}${/[.!?]$/.test(entry.verification) ? '' : '.'}</p>
    ${limitations}
    ${entry.editionNote && !entry.contents?.sections.length ? `<p>${esc(entry.editionNote)}</p>` : ''}
    ${registration ? `<p>${link(urls.registry, registration.id)} · Version ${esc(registration.version)} · Registered ${date(registration.registered_on)}</p>` : ''}
    <dl class="reader-resources">${renderList(resources, ([label, items]) =>
      items.some(([url]) => url) ? `<div><dt>${label}</dt><dd>${links(items)}</dd></div>` : '')}</dl>
    ${declarations(entry.theorems)}
    ${relatedDocuments}
  </div>`
}

function sourceItem(source) {
  const { url, title, location, relationship } = source
  const { hostname, pathname } = new URL(url)
  let publication = hostname.replace(/^www\./, '')
  if (hostname === 'arxiv.org') publication = 'arXiv ' + pathname.replace(/^\/(abs|html|pdf)\//, '')
  if (hostname === 'doi.org') publication = 'DOI ' + pathname.slice(1)
  const role = {
    background: 'Background', formalizes: 'Work formalized here',
    'independently-proves': 'Independent proof', adapts: 'Work adapted here',
  }[relationship]
  const details = [publication, role, title && location].filter(Boolean).join(' · ')
  return `<li>${link(url, title || location || url)}<p>${esc(details)}</p></li>`
}

function references(entry) {
  const sources = entry.sources.length ? `
    <ol class="reader-list reader-sources">${renderList(entry.sources, sourceItem)}</ol>` : ''
  const credits = entry.credits.length ? `
    <h3>Statement and prior work</h3>
    <ul class="reader-list">${renderList(entry.credits, c => `<li>
      ${link(c.url, c.name)}
      <p>${esc(c.role)}${c.note ? `. ${esc(c.note)}` : ''}</p>
    </li>`)}</ul>` : ''
  return sources + credits
}

function receivedSources(sources, entry) {
  const rows = renderList(sources, s => {
    const citation = entry.citations.find(c => c.url === s.url)
    const version = citation?.cited_source
    return `<li>
      <p class="eyebrow">${esc([sourceLabels[s.type], s.site].join(' · '))}</p>
      ${link(s.url, s.title)}
      <p>${esc(s.author)} · ${esc(s.location)}</p>
      <p>${esc(citation && citation.verified_on !== s.checked ? citation.note : s.note)}</p>
      <div class="reader-links">
        <span>Checked ${date(s.checked)}</span>
        ${version && version !== origin + resultPath(entry.id) ? link(version, 'Original link') : ''}
        ${link(citationPath + '#' + s.id, 'View in citation index', 'arrow')}
      </div>
    </li>`
  })
  return `<ul class="reader-list reader-received">${rows}</ul>`
}

function previousVersions(versions) {
  return `<ul class="reader-list">${renderList(versions, v => `<li>
    ${esc(v.title)}
    ${links([[v.source, 'Source ' + v.commit.slice(0, 10)], [v.proof, 'Proof'], [v.lean, 'Lean source'], [v.paper, 'Paper'], [v.check, 'Check']])}
    ${declarations(v.theorems)}
  </li>`)}</ul>`
}

function status(entry) {
  // A registration applies to the submitted theorem. Keep a narrower claim
  // or an unfinished audit visible before the reader opens the source.
  const labels = []
  if (/\bpartial (theorem|original conjecture|second clause)\b/i.test(entry.kind)) labels.push('Partial result')
  else if (/^Research progress/.test(entry.kind)) labels.push('Research progress')
  labels.push(entry.statusLabel)
  if (entry.track === 'archive' && /under audit/i.test(entry.verification)) labels.push('Under audit')
  return labels.join(' · ')
}

function citation(entry) {
  return `<p>Cite the source revision below and credit the original problem separately.</p>
    <div class="reader-bibtex">
      <div class="reader-bib-head"><span class="eyebrow">BibTeX</span>
      ${copy('data-copy="#bibtex"', 'Copy BibTeX', 'copy')}</div>
      <pre><code id="bibtex">${esc(entry.bibtex)}</code></pre>
    </div>`
}

function related(entry, corpus) {
  const linked = entry.relatedIds.map(id => corpus.byId.get(id))
  const sameProblem = linked.filter(r => r.groupId === entry.groupId)
  const other = linked.filter(r => r.groupId !== entry.groupId)
  const field = corpus.entries.filter(r => r.id !== entry.id && r.area === entry.area &&
    !entry.relatedIds.includes(r.id)).slice(0, Math.max(1, 3 - linked.length))
  const rows = items => `<ul class="reader-related">${renderList(items, r =>
    `<li><a href="${resultPath(r.id)}">
      <span>${esc(r.essay?.title ?? r.shortTitle)}</span>${icon('arrow', 20)}
      <small>${esc(status(r))} · ${date(r.date)}</small>
    </a></li>`)}</ul>`
  return `${sameProblem.length ? `
    <h3>${esc(entry.problem)}</h3>
    <p>${esc(entry.groupScope)}</p>${rows(sameProblem)}` : ''}
    ${other.length ? rows(other) : ''}
    ${field.length && linked.length ? `<h3>More in ${esc(entry.area.toLowerCase())}</h3>` : ''}
    ${field.length ? rows(field) : ''}
    ${link(areaPath(entry.area), `All ${entry.area.toLowerCase()} results`, 'arrow', 'text-link')}`
}

function articleSections(entry, corpus, hasFigure) {
  const { essay } = entry
  const sections = []
  if (essay) {
    sections.push(section('question', 'The question', prose(essay.question), 'prose'))
    const illustrated = entry.id === bellId
      ? link(gamePath,'Follow the illustrated argument','arrow','text-link reader-illustrated') : ''
    sections.push(section('finding', 'The result', prose(essay.finding) + illustrated, 'prose'))
  }
  if (hasFigure) sections.push(section('figure', 'Interactive figure', renderFigure(entry.id), 'diagram'))
  if (essay) {
    sections.push(section('idea', 'How it works', prose(essay.idea), 'prose'))
    sections.push(section('scope', 'Scope and prior work', prose(essay.scope), 'prose'))
  }
  sections.push(section('statement', entry.track === 'catalogue' ? 'Exact statement' : 'Statement and scope',
    `<h3 class="reader-original">${esc(entry.title)}</h3>
     ${prose(entry.statement)}
     ${entry.track === 'catalogue' ? `<p class="reader-kind">${esc(entry.kind)}</p>` : ''}`,
    essay ? 'record' : 'prose'))
  if (entry.notes) sections.push(section('passages', 'Reading guide', guideIndex(entry)))
  if (entry.contents?.sections.length) sections.push(section('paper', 'Paper contents', outline(entry)))
  sections.push(section('verification', 'Proof and verification', evidence(entry)))
  const refs = references(entry)
  if (refs) sections.push(section('references', 'Sources and credits', refs))
  const citations = entry.received.filter(s => s.group === 'papers' || s.group === 'mathworld')
  const mentions = otherSources(entry)
  if (citations.length) sections.push(section('citations', 'Citations received', receivedSources(citations, entry)))
  if (mentions.length) sections.push(section('mentions', 'Other mentions', receivedSources(mentions, entry)))
  if (entry.versions.length) sections.push(section('versions', 'Previous versions', previousVersions(entry.versions)))
  sections.push(section('cite', 'Cite this result', citation(entry)))
  sections.push(section('related', 'Related results', related(entry, corpus)))
  return sections
}

export function readerPage(entry, corpus) {
  const { id, essay, area, links: urls } = entry
  const title = essay?.title ?? entry.shortTitle
  const description = essay?.deck ?? entry.summary
  const path = resultPath(id)
  const hasFigure = figureIds.includes(id)
  const sections = articleSections(entry, corpus, hasFigure)
  const source = primarySource(urls)
  const statusLabel = status(entry)
  const assistance = entry.track === 'preprint' ? `with assistance from ${entry.models}` : 'with Codex from OpenAI'
  const body = `<article class="reader-article wrap">
    <div class="reader-progress script-only" role="progressbar" aria-label="Reading progress" aria-valuenow="0"></div>
    <header class="reader-head" data-permalink="${origin}${path}">
      <div class="reader-intro">
        <div class="reader-meta eyebrow">
          ${link(areaPath(area), area, null, 'reader-field')}
          <time datetime="${entry.date}">${date(entry.date)}</time>
          ${link('#verification', statusLabel, null, statusLabel.length > 22 ? 'reader-status reader-status-long' : 'reader-status')}
        </div>
        <h1${title.length > 38 ? ' class="reader-long-title"' : ''}>${esc(title)}</h1>
        <p class="reader-deck">${esc(description)}</p>
        <p class="reader-byline"><a href="https://nist.al/">Jaime Nistal</a> <span>${assistance}</span></p>
        <div class="reader-open">
          ${link(source.url, source.title, source.symbol, 'button primary')}
          ${hasFigure ? link('#figure', 'Explore figure', 'down', 'text-link') :
            urls.pdf ? link('#verification', 'Proof details', 'down', 'text-link') :
              link('#statement', 'Statement', 'down', 'text-link')}
        </div>
      </div>
      <div class="reader-plate" aria-hidden="true">${engraving(area)}</div>
    </header>
    <div class="reader-grid">
      ${contents(sections, source)}
      ${tools(entry)}
      <div class="reader-content">
        ${renderList(sections, s => `<section class="reader-section reader-${s.type}" id="${s.id}">
          <h2 aria-label="${esc(s.label)}">${esc(s.label)}<a class="reader-anchor" aria-label="Link to ${esc(s.label)}" href="#${s.id}">${icon('link', 17)}</a></h2>${s.content}
        </section>`)}
      </div>
    </div>
  </article>${readingRoom(entry,title,statusLabel)}`
  return {
    path, title, description, body, entry, className: 'reader', reviewLabel: statusLabel,
    styles: ['reader', ...(entry.renderer ? ['folio'] : []), ...(hasFigure ? ['figures'] : [])],
    scripts: ['reader', ...(entry.renderer ? ['folio'] : []), ...(hasFigure ? ['figures'] : [])],
    structured: {
      '@type': 'ScholarlyArticle', headline: entry.title, alternativeHeadline: title,
      description, abstract: entry.statement, datePublished: entry.date, inLanguage: 'en',
      url: origin + path, articleSection: area, version: entry.commit,
      author: { '@type': 'Person', name: 'Jaime Nistal', url: 'https://nist.al/' },
      creditText: 'Jaime Nistal ' + assistance,
      publisher: { '@type': 'Organization', name: 'Conjecture Lab', url: origin },
      isBasedOn: urls.source,
      sameAs: [urls.registry, urls.aixiv].filter(Boolean),
      citation: entry.sources.map(s => s.url),
      ...(urls.pdf ? { encoding: { '@type': 'MediaObject', contentUrl: origin + urls.pdf, encodingFormat: 'application/pdf' } } : {}),
    },
  }
}
