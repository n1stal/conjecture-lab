import { escape as esc, icon, link, numeral, renderList, resultPath } from './html.mjs'
import { path as gamePath, title as gameTitle } from '../visual/page.mjs'
import { compressionPattern } from './home.mjs'
import { cumulative, number } from '../compression/index.mjs'
import { route, title as pairTitle } from '../compression/storage/index.mjs'
import { saving } from '../compression/storage/measure.mjs'
import { figureIds, figureTitles, renderThumbnail } from '../figures/index.mjs'
import { citationPath } from './reference-index.mjs'

const captions = {
  'amnesiac-flooding': 'Vary the number of sources and follow a message through the network round by round.',
  'outcome-equality-bell-facet': 'Find the one test this classical strategy misses. Then try the quantum strategy.',
  'wigner-inner-interference': 'Reverse one interference pattern. What happens to its square and to the probability of a measurement?',
  'symplectic-hexhouse-octagon': 'Slide one point by a hundredth. Why does the path now take four times as long to return?',
  'stanley-zanello-unimodality': 'Count staircases in two boxes. Why does shifting one list by a single step erase the only one-square shape?',
  'unique-best-ellipsoid': 'Slide an ellipse over a square. When is there room for a second, equally good fit?',
  'fermi-ulam-bernoulli-returns': 'Follow a particle through ten periods of a moving wall. Which collisions fall in the low-speed window?',
  'erdos-sos-weak-intersections-1986': 'Choose two sets on the wheel. Can the seventeenth set leave out the hub and still share an edge with every other set?',
  'klr-subunit-area-exact-leading': 'Add roots around the unit circle and watch the area of the petals shrink.',
  'erdos-nonseparable-centroid-radius-1976': 'Move the roots apart. What happens to the tips of the curve when a gap opens?',
  'erdos-graham-1979-infinite-triplefree-density': 'Pick a number, then double and triple it. Can all three numbers survive the sieve?',
  'eccles-rooted-families': 'Follow 1 through five sets. Which four does it root, and which pair is missing?',
  'frankl-bound-385': 'Choose a few sets and see which others their unions force you to include.',
  'duffus-sands-1999': 'Eight choices form a cube. Add a ninth and see where the mean crosses its target.',
  'vancott-zhang-nine-ten': 'Make 8 with the fewest coins. Add a coin worth 7 to fix the greedy rule, then find its next mistake.',
}

function libraryHeader(title, intro) {
  return `<header class="library-head">
    <h1 class="page-title">${esc(title)}</h1>
    <p class="page-intro">${esc(intro)}</p>
  </header>`
}

export function figuresPage(corpus) {
  const title = 'Interactive figures'
  const description = 'Trace a message through a network, try a quantum strategy or move the roots of a polynomial. Each figure lets you change the example and follow the calculation.'
  return {
    path: '/figures/', title, description, styles: ['library', 'figures'], scripts: ['figures'], className: 'library',
    body: `<div class="wrap library-inner">
      ${libraryHeader(title, description)}
      <a class="library-argument" href="${gamePath}">
        <img src="/images/questions-small.webp" alt="" width="420" height="420">
        <div>
          <div class="eyebrow">Illustrated argument</div>
          <h2>${esc(gameTitle)}</h2>
        </div>
        <p>Alice and Bob can agree on a plan that passes 41 tests. What stops them from passing the last one?</p>
        <span class="text-link">Follow the argument ${icon('arrow',18)}</span>
      </a>
      <div class="library-gallery">
        ${renderList(figureIds, (id, i) => {
          const entry = corpus.byId.get(id)
          return `<a class="library-plate" data-plate="${id}" href="${resultPath(id)}#figure">
            <figure>
              <div class="library-plot">
                <div class="plate-key">
                  <span class="plate-number">Fig. ${numeral(i + 1)}</span>
                  <span class="eyebrow">${esc(entry.area)}</span>
                  <span class="plate-expand">${icon('expand',18)}</span>
                </div>
                ${renderThumbnail(id)}
              </div>
              <figcaption>
                <h2>${esc(figureTitles[id])}</h2>
                <p>${esc(captions[id] ?? entry.summary)}</p>
              </figcaption>
            </figure>
          </a>`
        })}
      </div>
      <dialog class="figure-window" aria-label="Interactive figure">
        <div class="gallery-controls">
          <div class="eyebrow" data-caption aria-live="polite" aria-atomic="true"></div>
          <button type="button" data-step="-1" aria-label="Previous figure">${icon('left')}</button>
          <button type="button" data-step="1" aria-label="Next figure">${icon('arrow')}</button>
          <button type="button" data-close aria-label="Close figure" autofocus>${icon('close',22)}</button>
        </div>
        <div class="gallery-live"></div>
        <div class="gallery-paper"><a class="text-link">Read the result ${icon('arrow',18)}</a></div>
      </dialog>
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
  return `<a class="library-study library-pair" href="${route}">
    <div class="library-pair-print"><img src="/images/pair-760.webp" width="760" height="760" alt=""
      srcset="/images/pair-360.webp 360w, /images/pair-760.webp 760w"
      sizes="(max-width:760px) 76vw, 39vw"></div>
    <div class="library-study-copy">
      <div class="eyebrow">Hutter Prize experiment · Storage test</div>
      <h2>${pairTitle}</h2>
      <p>Can the same neural network fit in fewer bytes? We checked every value and saved ${number(saving)} bytes across the two files, keeping the original compressed text.</p>
      <span class="text-link">Compare the files ${icon('arrow')}</span>
    </div>
  </a>
  <a class="library-study" href="/notebooks/hutter-prize/">
    ${studyCover()}
    <div class="library-study-copy">
      <div class="eyebrow">Hutter Prize experiment · Earlier study</div>
      <h2>A smaller model, a longer message</h2>
      <p>We shrank the neural model in Riley Leff’s Brainfreeze. Compressing the first ${(size / 1e6).toFixed(1)} MB of its Wikipedia redirect block then took ${number(extra)} extra bytes. We stopped before the full run and submitted no entry.</p>
      <span class="text-link">Read the experiment ${icon('arrow')}</span>
    </div>
  </a>`
}

function notebookSources(note) {
  const count = note.received.length
  if (!count) return ''
  const url = citationPath + '?work=' + note.id + '#' + note.received[0].id
  return link(url, count === 1 ? '1 reference' : `${count} references`, 'arrow', 'library-references')
}

function workingNote(note) {
  return `<li id="${esc(note.id)}">
    <a class="library-note" href="${esc(note.url)}">
      <span class="eyebrow">${esc(note.area)}</span>
      <h3>${esc(note.title)}</h3>
      <p>${esc(note.summary)}</p>
      ${icon('external', 21)}
    </a>
    ${notebookSources(note)}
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
          ${notebookSources(item)}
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
