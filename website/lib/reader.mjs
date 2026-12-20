import { areaPath, date, escape as esc, icon, link, origin, paragraphs, renderList,
  resultPath, saveButton } from './html.mjs'
import { figureIds, renderFigure } from '../figures/index.mjs'

const links = items => `<div class="reader-links">${renderList(items, ([url, label]) => link(url, label))}</div>`
const section = (id, label, content, type = 'record') => ({ id, label, content, type })
const copy = (attribute, label, symbol) =>
  `<button type="button" class="reader-copy script-only" ${attribute}>${icon(symbol, 17)}${label}</button>`

function tools(entry) {
  const { pdf, proof, lean, source } = entry.links
  const primary = pdf ? 'Read paper' : proof ? 'Proof record' : lean ? 'Lean source' : 'View source'
  return `<aside class="reader-tools" aria-label="Article tools">
    ${link(pdf || proof || lean || source, primary, pdf ? 'pdf' : 'external', 'button primary')}
    ${pdf && lean ? link(lean, 'Lean source', 'external', 'reader-tool-secondary') : ''}
    <div class="reader-actions">
      ${saveButton(entry.id, entry.title)}
      ${link('#cite', 'Cite', 'down', 'reader-cite-link')}
      ${copy('data-copy-url', 'Copy link', 'link')}
    </div>
  </aside>`
}

function contents(sections) {
  const list = `<ol>${renderList(sections, s => `<li><a href="#${s.id}">${esc(s.label)}</a></li>`)}</ol>`
  return `<nav class="reader-toc" aria-label="In this article">
    <div class="reader-toc-desktop"><p class="eyebrow">In this article</p>${list}</div>
    <details class="reader-toc-mobile">
      <summary>In this article ${icon('chevron', 16)}</summary>${list}
    </details>
  </nav>`
}

function declarations(theorems) {
  if (!theorems.length) return ''
  return `<details class="reader-declarations">
    <summary>Lean declarations (${theorems.length})</summary>
    <ul>${renderList(theorems, t => `<li><code>${esc(t)}</code></li>`)}</ul>
  </details>`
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
  const citations = entry.citations.length ? `
    <h3>Citations received</h3>
    <ul class="reader-list">${renderList(entry.citations, c => `<li>
      ${link(c.url, c.title)}
      <p>${esc(c.note)}</p>
      <p>Checked ${date(c.verified_on)} · ${link(c.cited_source, 'Cited version')}</p>
    </li>`)}</ul>` : ''
  return sources + credits + citations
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
    sections.push(section('question', 'The question', paragraphs(essay.question), 'prose'))
    sections.push(section('finding', 'The result', paragraphs(essay.finding), 'prose'))
  }
  if (hasFigure) sections.push(section('figure', 'Interactive figure', renderFigure(entry.id), 'diagram'))
  if (essay) {
    sections.push(section('idea', 'How it works', paragraphs(essay.idea), 'prose'))
    sections.push(section('scope', 'Scope and prior work', paragraphs(essay.scope), 'prose'))
  }
  sections.push(section('statement', entry.track === 'catalogue' ? 'Exact statement' : 'Statement and scope',
    `<h3 class="reader-original">${esc(entry.title)}</h3>
     ${paragraphs(entry.statement)}
     ${entry.track === 'catalogue' ? `<p class="reader-kind">${esc(entry.kind)}</p>` : ''}`,
    essay ? 'record' : 'prose'))
  sections.push(section('verification', 'Proof and verification', evidence(entry)))
  const refs = references(entry)
  if (refs) sections.push(section('references', 'Sources and credits', refs))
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
  const body = `<article class="reader-article wrap">
    <header class="reader-head">
      <div class="reader-meta eyebrow">
        ${link(areaPath(area), area, null, 'reader-field')}
        <time datetime="${entry.date}">${date(entry.date)}</time>
        ${link('#verification', status(entry), null, 'reader-status')}
      </div>
      <h1>${esc(title)}</h1>
      <p class="reader-deck">${esc(description)}</p>
      <p class="reader-byline"><a href="https://nist.al/">Jaime Nistal</a> <span>with Codex from OpenAI</span></p>
    </header>
    <div class="reader-grid">
      ${contents(sections)}
      ${tools(entry)}
      <div class="reader-content">
        ${renderList(sections, s => `<section class="reader-section reader-${s.type}" id="${s.id}">
          <h2>${esc(s.label)}</h2>${s.content}
        </section>`)}
      </div>
    </div>
  </article>`
  return {
    path, title, description, body, entry, className: 'reader',
    styles: hasFigure ? ['reader', 'figures'] : ['reader'],
    scripts: hasFigure ? ['figures'] : [],
    structured: {
      '@type': 'ScholarlyArticle', headline: entry.title, alternativeHeadline: title,
      description, abstract: entry.statement, datePublished: entry.date, inLanguage: 'en',
      url: origin + path, articleSection: area, version: entry.commit,
      author: { '@type': 'Person', name: 'Jaime Nistal', url: 'https://nist.al/' },
      creditText: 'Jaime Nistal with Codex from OpenAI',
      publisher: { '@type': 'Organization', name: 'Conjecture Lab', url: origin },
      isBasedOn: urls.source,
      sameAs: [urls.registry, urls.aixiv].filter(Boolean),
      citation: entry.sources.map(s => s.url),
      ...(urls.pdf ? { encoding: { '@type': 'MediaObject', contentUrl: origin + urls.pdf, encodingFormat: 'application/pdf' } } : {}),
    },
  }
}
