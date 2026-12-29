import citations from '../data/citations.json' with { type: 'json' }
import { date, escape as esc, icon, link, origin, renderList, repo, resultPath } from './html.mjs'

const { papers, manuscripts, mathworld, quantum, assessments } = citations
const direct = [...papers, ...manuscripts]
const workCount = records => new Set(records.flatMap(r => r.works)).size
export const citationPath = '/citations/'
export const citationTitle = 'Citations and follow-up work'
export const citationSummary = `${direct.length} papers and manuscripts cite ${workCount(direct)} works by Jaime Nistal. Explore the passages and the results they reference.`

const groups = [
  ['papers', 'Papers and preprints', papers],
  ['manuscripts', 'Repository manuscripts', manuscripts],
  ['mathworld', 'Wolfram MathWorld', mathworld,
    `These ${mathworld.length} encyclopedia articles cover ${workCount(mathworld)} results. The change-making article cites two different proofs.`],
  ['quantum', 'Open Quantum Problems', quantum,
    'These entries discuss a range of contributions, from partial results to formal proofs. Each entry describes its own checks and limits.'],
  ['assessments', 'AI Proof Watch', assessments,
    'These assessments discuss the mathematical claims, the role of AI and the evidence available for each result.'],
]

function citedWork(id, byId) {
  const entry = byId.get(id)
  if (entry) return { title:entry.shortTitle, url:origin + resultPath(id) }
  const work = citations.other[id]
  if (!work) throw Error(`Unknown cited work: ${id}`)
  return work
}

// Publish resolved targets so the downloadable file also works away from the site.
export function citationData({ byId }) {
  return {
    asOf:citations.asOf,
    groups:groups.map(([id, title, records, intro]) => ({
      id, title, intro, records:records.map(r => ({
        ...r, works:r.works.map(key => citedWork(key, byId)),
      })),
    })),
  }
}

function reference({ id, author, title, url, location, note, works }) {
  return `<li id="${id}" class="reference">
    <div>
      ${author ? `<p class="ref-author">${esc(author)}</p>` : ''}
      <h3>${link(url, title, 'external', 'ref-title')}</h3>
      ${location ? `<p class="ref-location">${esc(location)}</p>` : ''}
      ${note ? `<p class="ref-note">${esc(note)}</p>` : ''}
    </div>
    <div class="ref-works"><span class="eyebrow">Cited work</span>
      ${renderList(works, w => link(w.url, w.title, w.url.startsWith(origin + '/') ? 'arrow' : 'external', 'ref-target'))}
    </div>
  </li>`
}

export function citationsPage(data) {
  return {
    path:citationPath, title:citationTitle, description:citationSummary,
    className:'citations', styles:['citations'], scripts:['citations'],
    body:`<article class="wrap citation-index">
      <header>
        <p class="eyebrow">References checked ${date(data.asOf)}</p>
        <h1 class="page-title">${citationTitle}</h1>
        <p class="page-intro">${citationSummary}</p>
        ${link('/catalogue/citations/', 'Search the full citation index', 'arrow', 'text-link')}
      </header>
      <section aria-label="Selected examples" class="citation-examples">
        <a href="#kang"><span class="eyebrow">An earlier proof ${icon('down',16)}</span>
          <h2>Hexhouse billiards</h2><p>Sungwoo Kang credits Nistal with the first proof for lattice Hexhouses and extends the result to all real parameters.</p></a>
        <a href="#cao-xiao"><span class="eyebrow">A method reused ${icon('down',16)}</span>
          <h2>Bipartite graphs</h2><p>Xu Cao and Wenxuan Xiao adapt Nistal’s method of joining graphs at a vertex to construct examples without odd cycles.</p></a>
        <a href="#mathworld"><span class="eyebrow">In the encyclopedia ${icon('down',16)}</span>
          <h2>Wolfram MathWorld</h2><p>${mathworld.length} entries describe ${workCount(mathworld)} results, from how a message spreads through a network to the limits of a quantum game.</p></a>
      </section>
      <div class="citation-layout">
        <aside>
          <div class="ref-filter script-only">
            <label for="ref-search">Find a reference</label>
            <input id="ref-search" type="search" placeholder="Author, title or topic" autocomplete="off" aria-controls="ref-results">
            <p role="status" id="ref-count"></p>
          </div>
          <nav aria-label="Reference sections">
            ${renderList(data.groups, g => `<a href="#${g.id}">${esc(g.title)}<span>${g.records.length}</span></a>`)}
          </nav>
          ${link('/citations.json','Download data (JSON)','download','text-link')}
        </aside>
        <div id="ref-results">
          <p class="ref-method">We count each citing manuscript once across editions and hosts. Separately titled companion papers count individually. We list reference works and assessments separately. A citation can acknowledge earlier work without relying on it and does not establish peer review.</p>
          ${renderList(data.groups, g => `<section class="ref-group" id="${g.id}">
            <h2>${esc(g.title)}</h2>
            ${g.intro ? `<p>${esc(g.intro)}</p>` : ''}
            <ul>${renderList(g.records, reference)}</ul>
          </section>`)}
          <p class="ref-empty" hidden>No references match. <button type="button">Clear search</button></p>
          <details class="ref-history">
            <summary>How later corrections affect the count</summary>
            <p>${link('https://research.luminaryoddities.org/LO-2026-0514/v/7','Edition 7 of Schubr’s paper')} added credit for Nistal’s proof of two parts of the Deb–Sokal conjecture. The index counts the paper once, using the later edition linked above.</p>
            <p>The authors of ${link('https://github.com/73is37backwards/loose-ends/pull/142','Loose Ends')} removed a duplicate simplex result after finding earlier solutions, including ${link(repo + '/blob/6da7d9b8df4fb59d885f96c91f738a1d94ba1c7f/research/2026-12-09-quantum/simplex-shadow-covering-exact-optimum/PROOF.md','Nistal’s proof')}. That correction is a project record, so it adds nothing to the manuscript count.</p>
          </details>
          <p class="ref-correction">This is a dated selection. To suggest a correction or an addition, ${link(repo + '/issues/new','share the source and page number')}.</p>
        </div>
      </div>
    </article>`,
  }
}
