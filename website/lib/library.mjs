import { escape as esc, icon, link, numeral, renderList, resultPath } from './html.mjs'
import { compressionPattern } from './home.mjs'
import { cumulative, number } from '../compression/index.mjs'
import { figureIds, figureTitles, renderThumbnail } from '../figures/index.mjs'

const captions = {
  'amnesiac-flooding': 'Vary the number of sources and follow a message through the network round by round.',
  'outcome-equality-bell-facet': 'Switch between local and quantum strategies to find the test that separates them.',
  'klr-subunit-area-exact-leading': 'Add roots around the unit circle and watch the area of the petals shrink.',
  'erdos-nonseparable-centroid-radius-1976': 'Move the roots apart. What happens to the tips of the curve when a gap opens?',
  'erdos-graham-1979-infinite-triplefree-density': 'Pick a number, then double and triple it. Can all three numbers survive the sieve?',
  'frankl-bound-385': 'Choose a few sets and see which others their unions force you to include.',
}

function libraryHeader(title, intro) {
  return `<header class="library-head">
    <h1 class="page-title">${esc(title)}</h1>
    <p class="page-intro">${esc(intro)}</p>
  </header>`
}

export function figuresPage(corpus) {
  const title = 'Interactive figures'
  const description = 'Trace a message through a graph or change the roots of a polynomial. Each figure opens in the paper’s companion essay.'
  return {
    path: '/figures/', title, description, styles: ['library', 'figures'], className: 'library',
    body: `<div class="wrap library-inner">
      ${libraryHeader(title, description)}
      <div class="library-gallery">
        ${renderList(figureIds, (id, i) => {
          const entry = corpus.byId.get(id)
          return `<a class="library-plate" href="${resultPath(id)}#figure">
            <figure>
              <div class="library-plot">${renderThumbnail(id)}</div>
              <figcaption>
                <div class="eyebrow"><span>Fig. ${numeral(i + 1)}</span> ${esc(entry.area)}${icon('arrow', 21)}</div>
                <h2>${esc(figureTitles[id])}</h2>
                <p>${esc(captions[id] ?? entry.summary)}</p>
              </figcaption>
            </figure>
          </a>`
        })}
      </div>
    </div>`,
  }
}

// Draw the study's cumulative extra output over the binary cover.
function studyCover() {
  const last = cumulative.at(-1)
  const points = cumulative.map(({ size, extra }) => [
    Math.round(600 * size / last.size), Math.round(340 * (1 - extra / last.extra)),
  ])
  return `<div class="library-pattern" aria-hidden="true">
    ${compressionPattern()}
    <svg viewBox="0 0 600 340" class="library-trace">
      <path d="M0 340L${points.join('L')}" fill="none" stroke="white" stroke-width="1.8"/>
      ${renderList(points.slice(0, -1), ([x, y]) => `<path d="M${x} ${y}V340" stroke="currentColor" stroke-opacity=".5" stroke-dasharray="2 5"/>
        <circle cx="${x}" cy="${y}" r="4.3" fill="white"/>`)}
    </svg>
  </div>`
}

function experiment() {
  const { size, extra } = cumulative.at(-1)
  return `<a class="library-study" href="/notebooks/hutter-prize/">
    ${studyCover()}
    <div class="library-study-copy">
      <div class="eyebrow">Hutter Prize experiment</div>
      <h2>A smaller model, a longer message</h2>
      <p>We shrank the neural model in Riley Leff’s Brainfreeze. Compressing the first ${(size / 1e6).toFixed(1)} MB of its Wikipedia redirect block then took ${number(extra)} extra bytes. We stopped before the full run and submitted no entry.</p>
      <span class="text-link">Read the experiment ${icon('arrow')}</span>
    </div>
  </a>`
}

function workingNote(note) {
  return `<li id="${esc(note.id)}">
    <a class="library-note" href="${esc(note.url)}">
      <span class="eyebrow">${esc(note.area)}</span>
      <h3>${esc(note.title)}</h3>
      <p>${esc(note.summary)}</p>
      ${icon('external', 21)}
    </a>
  </li>`
}

function provisionalNotes(archive) {
  return `<section class="library-section" id="archive">
    <h2>Provisional research</h2>
    <p>${esc(archive.description)}</p>
    <details class="library-archive">
      <summary><span>${esc(archive.title)}</span><span class="eyebrow">${archive.count} notes</span>${icon('plus', 24)}</summary>
      <ol role="list">
        ${renderList(archive.items, (item, i) => `<li id="${esc(item.id)}">
          <a href="${esc(item.url)}"><span class="eyebrow" aria-hidden="true">${numeral(i + 1)}</span>
            <span>${esc(item.title)}</span>${icon('external', 16)}
          </a>
        </li>`)}
      </ol>
      ${link(archive.url, 'Collection index on GitHub', 'external', 'text-link')}
    </details>
  </section>`
}

export function notebooksPage(corpus) {
  const title = 'Research notebooks'
  const description = 'These notebooks record experiments, partial proofs and failed attempts. We keep them separate from published results.'
  return {
    path: '/notebooks/', title, description, styles: ['library'], className: 'library',
    body: `<div class="wrap library-inner">
      ${libraryHeader(title, description)}
      ${experiment()}
      <section class="library-section" id="open-problems">
        <h2>Open problems</h2>
        <p>Each notebook follows an unfinished argument. Open the notes on GitHub to see where the gaps remain.</p>
        <ul role="list">${renderList(corpus.notebooks, workingNote)}</ul>
      </section>
      ${provisionalNotes(corpus.notebookArchive)}
    </div>`,
  }
}
