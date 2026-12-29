import { date, escape as esc, icon, link, renderList } from './html.mjs'
import { citationPath, registerPath, sourceLabels } from './reference-index.mjs'

// The plate uses one point per work and one curve per distinct citation pair.
// Order the right-hand points by first appearance, with the two arcs opposed.
function plate(papers) {
  const keys = [...new Set(papers.flatMap(s => s.cites))]
  function point(i, n, right) {
    const t = i / Math.max(1, n - 1)
    const x = 82 - 64 * Math.sin(Math.PI * t)
    return [(right ? 488 - x : x).toFixed(2), (14 + 186 * t).toFixed(2)]
  }
  const dot = ([x, y]) => `<circle cx="${x}" cy="${y}" r="2.35"/>`
  const left = papers.map((s, i) => point(i, papers.length, false))
  const right = keys.map((id, i) => point(keys.length - i - 1, keys.length, true))
  const edges = renderList(papers, (s, i) => renderList(s.cites, id => {
    const [x, y] = left[i]
    const [a, b] = right[keys.indexOf(id)]
    return `<path d="M${x} ${y} C215 ${y}, 273 ${b}, ${a} ${b}"/>`
  }))
  return `<figure class="citation-plate">
    <svg viewBox="0 0 488 214" width="488" height="214" role="img"
      aria-label="Each curve joins a citing paper or manuscript on the left to one of the works it cites on the right.">
      <g fill="none" stroke="currentColor" stroke-width="1" stroke-opacity=".74">${edges}</g>
      <g fill="currentColor">${renderList(left, dot)}${renderList(right, dot)}</g>
    </svg>
    <figcaption class="eyebrow"><span>${papers.length} citing works</span><span>${keys.length} cited works</span></figcaption>
  </figure>`
}

function heading({ papers, workCount, checked }) {
  const manuscripts = papers.filter(s => s.type === 'manuscript').length
  return `<header class="citation-head">
    <div>
      <a class="eyebrow citation-back" href="/catalogue/">${icon('left', 16)} Catalogue</a>
      <h1 class="page-title">Citations</h1>
      <p class="citation-intro">${papers.length} papers and manuscripts cite ${workCount} works by Jaime Nistal.</p>
      <div class="citation-info">
        <time datetime="${esc(checked)}">Checked ${date(checked)}</time>
        <details>
          <summary>How we count ${icon('chevron', 14)}</summary>
          <p>The total covers ${papers.length - manuscripts} papers and preprints plus ${manuscripts} repository manuscripts. We count each title once across editions and hosts. Separately titled follow-ups count individually. The cited works include research notes and preprints outside the catalogue. A citation does not imply peer review.</p>
          <p>MathWorld articles, proof credits, reviews and other records appear separately. Each result’s own citation count includes papers, manuscripts and MathWorld articles.</p>
          ${link('/citations/', 'Selected examples and follow-up work', 'arrow')}
        </details>
        <a class="inline-link" href="${registerPath}" download="conjecture-lab-citations.json">Full data (JSON) ${icon('download', 15)}</a>
      </div>
    </div>
    ${plate(papers)}
  </header>`
}

function filters(groups) {
  const total = groups.reduce((sum, group) => sum + group.records.length, 0)
  const options = [['', 'All records', total], ...groups.map(g => [g.id, g.title, g.records.length])]
  const nav = `<nav class="citation-types" aria-label="Browse by source type">
    <h2 class="eyebrow">Source type</h2>
    ${renderList(options, ([id, title, count]) => `<a data-type="${id}" href="#${id || 'sources'}"${id ? '' : ' aria-current="true"'}>
      ${esc(title)} <span>${count}</span></a>`)}
  </nav>`
  const search = `<form class="citation-search script-only" role="search" aria-label="Citation index" autocomplete="off">
      <label>${icon('search', 20)}<input type="search" name="q" aria-label="Search citations"
        placeholder="Search by author, title or result" spellcheck="false"></label>
      <select aria-label="Source type" name="type">
        ${renderList(options, ([id, title, count]) => `<option value="${id}">${esc(title)} (${count})</option>`)}
      </select>
      <div class="citation-filtered" hidden>
        <span role="status" aria-atomic="true"></span>
        <button type="button">Clear filters ${icon('close', 14)}</button>
      </div>
    </form>`
  return { nav, search }
}

function workLinks(source) {
  const direct = source.group === 'papers' || source.group === 'mathworld'
  const targets = renderList(source.references, t => {
    const local = t.url.startsWith('/')
    const anchor = local && source.group !== 'other' ? (direct ? '#citations' : '#mentions') : ''
    return `<li>${link(t.url + anchor, t.title, local ? 'arrow' : 'external')}</li>`
  })
  return `<div class="citation-targets"><span class="eyebrow">${direct ? 'Cites' : 'Related'}</span><ul>${targets}</ul></div>`
}

function additionalLinks(links) {
  if (!links.length) return ''
  if (links.length === 1) return link(links[0].url, links[0].label)
  return `<details>
    <summary>${links.length} more links ${icon('chevron', 14)}</summary>
    <ul>${renderList(links, l => `<li>${link(l.url, l.label)}</li>`)}</ul>
  </details>`
}

function record(s) {
  const targets = new Set(s.references.flatMap(t => [t.id, t.owner]).filter(Boolean))
  const byline = [s.author, s.author.includes(s.site) ? '' : s.site].filter(Boolean)
  const kind = ['manuscript', 'discussion', 'review', 'contribution'].includes(s.type) ? sourceLabels[s.type] : ''
  if (kind) byline.push(kind)
  return `<li class="citation-record" id="${s.id}" data-works="${esc([...targets].join(' '))}">
    <div class="citation-byline">
      <span>${esc(byline.join(' · '))}</span>
      <a class="citation-anchor" href="#${s.id}" aria-label="Link to record ${s.id}">${icon('link', 13)} ${s.id}</a>
    </div>
    <h3><a href="${esc(s.url)}">${esc(s.title)}&nbsp;${icon('external', 18)}</a></h3>
    <p>${esc(s.note)}</p>
    ${workLinks(s)}
    <div class="citation-proof"><span>${esc(s.location)}</span>${additionalLinks(s.links)}</div>
  </li>`
}

function section(group) {
  return `<section id="${group.id}" class="citation-group">
    <h2>${esc(group.title)} <span>${group.records.length}</span></h2>
    ${group.note ? `<p>${esc(group.note)}</p>` : ''}
    <ol role="list">${renderList(group.records, record)}</ol>
  </section>`
}

export function citationPage({ citationIndex: index }) {
  const { groups } = index
  const { nav, search } = filters(groups)
  return {
    path: citationPath, title: 'Citations', className: 'citations', styles: ['reference-index'], scripts: ['reference-index'],
    description: 'Find papers and manuscripts that cite work by Jaime Nistal, alongside MathWorld articles, proof credits, reviews and discussions.',
    body: `<div class="wrap citation-index">
      ${heading(index)}
      <div class="citation-body" id="sources">
        ${nav}
        <div class="citation-results">
          ${search}
          ${renderList(groups, section)}
          <div class="citation-empty" hidden><h2>No matching records</h2>
            <p>Try a shorter name or clear the filters to search all sources.</p></div>
        </div>
      </div>
    </div>`,
  }
}
