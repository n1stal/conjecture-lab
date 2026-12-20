import { escape as esc, origin, renderList, icon, sectionHead, resultPath, numeral, date, link, areaPath } from './html.mjs'
import { figureIds } from '../figures/index.mjs'
import { cover } from './cover.mjs'

// The cover is a print of the first study. The three constructions use the
// same forty-two strands, read in reverse order from the original exhibition.
const studies = [
  {
    key:'klr-subunit-area-exact-leading', anchor:'roots', shape:3,
    heading:'The area around a polynomial’s roots',
    lead:'Place points in the closed unit disk. Shade the region where the product of the distances to those points falls below a fixed number between zero and one. How small can that region be?',
    model:'Ten roots of unity',
    description:'Each dot is a root of z¹⁰ − 1. Looking down on the petals reveals four level curves of |z¹⁰ − 1|, each at a different height.',
    action:'Change the roots',
  },
  {
    key:'amnesiac-flooding', anchor:'broadcast', shape:2,
    heading:'A network falls silent in three rounds',
    lead:'Four vertices start a broadcast on a network of 24. The last messages go out a full round earlier than Turau’s conjecture allows. The same construction works for any number of sources from four onward.',
    model:'The broadcast network',
    description:'Four gold vertices send the first messages. The 20 vertices around the rim form an open path. Four more turn segments of the path into triangles.',
    action:'Run the broadcast',
  },
  {
    key:'outcome-equality-bell-facet', anchor:'bell', shape:1,
    heading:'A perfect score with four colors',
    lead:'Two players answer questions separately. The best classical strategy passes 41 of 42 tests. By sharing an entangled pair, the players can pass all 42.',
    model:'The Bell game',
    description:'Each ring holds ten possible questions for one player. Six gold links require matching answers. The other 36 require different answers.',
    action:'Compare strategies',
  },
]

const film = `<dialog class="film" aria-label="Conjecture Lab short film">
  <button type="button" class="round-tool" data-close aria-label="Close film">${icon('close',24)}</button>
  <div class="film-frame">
    <video controls playsinline preload="none" data-poster="/images/chalk.webp" aria-label="Where does a proof begin?">
      <source data-src="/film.mp4" type="video/mp4">
      <source data-src="/film.webm" type="video/webm">
      <track kind="captions" label="English" data-src="/film.vtt" srclang="en">
      <a href="/film.mp4">Download the film</a>
    </video>
    <div class="film-actions"><a href="/about/#film">Read the transcript ${icon('arrow',16)}</a>
      <a href="/film.mp4" download="Conjecture Lab.mp4">Download film ${icon('download',16)}</a></div>
  </div>
</dialog>`

const models = [
  ...studies,
  {shape:0, model:'The trefoil',description:'The 42 strands from the Bell game follow a single trefoil knot. Its simplest planar diagram has three crossings.'},
]

function mask(i) {
  return `<div class="chapter-art" aria-hidden="true"><img src="/images/artwork-${i}.webp" width="1280" height="1280" alt="" loading="lazy"></div>`
}

function tools() {
  return `<div class="stage-ui script-only">
    <a class="scroll-hint" href="#broadcast"><span>${icon('down',18)}</span><span>Next result</span></a>
    <nav class="chapter-nav" aria-label="Research highlights">
      ${renderList(studies,(m,i)=>`<a href="#${m.anchor}" aria-label="${numeral(i+1)} ${esc(m.model)}" ${i===0 ? 'aria-current="step"' : ''}>
        <span>${numeral(i+1)}</span><i></i>
      </a>`)}
    </nav>
    <div class="stage-actions">
      <button type="button" class="inspect-model" aria-haspopup="dialog" aria-label="Inspect model">${icon('expand',17)}<span>Inspect model</span></button>
    </div>
  </div>`
}

function inspector() {
  return `<dialog class="inspector" aria-label="Mathematical models">
    <div class="inspector-view">
      <div class="inspect-target" tabindex="0" role="group" aria-label="Model view" aria-describedby="inspect-instructions"></div>
      <header>
        <span class="eyebrow">Model <span data-number>01</span> / 04</span>
        <button type="button" class="round-tool" data-close aria-label="Close model" autofocus>${icon('close',22)}</button>
      </header>
      <div class="inspector-meta">
        <button type="button" class="round-tool" data-model="-1" aria-label="Previous model">${icon('left',21)}</button>
        <div aria-live="polite">
          ${renderList(models,(m,i)=>`<div class="model-text" data-shape="${m.shape}" ${i ? 'hidden' : ''}>
            <h2>${esc(m.model)}</h2><p>${esc(m.description)}</p>
            ${m.key ? link(resultPath(m.key)+'#figure',m.action,'arrow','text-link') : ''}
          </div>`)}
        </div>
        <button type="button" class="round-tool" data-model="1" aria-label="Next model">${icon('arrow',21)}</button>
      </div>
      <div class="inspector-tools">
        <span id="inspect-instructions">Drag or use arrow keys to rotate</span>
        <div>
          <button type="button" data-zoom="-1" aria-label="Zoom out">−</button>
          <button type="button" data-reset>Reset</button>
          <button type="button" data-zoom="1" aria-label="Zoom in">+</button>
        </div>
      </div>
    </div>
  </dialog>`
}

function chapter(entry, story, i) {
  if (!entry?.featured || !entry.essay || !figureIds.includes(entry.id)) throw Error(`Unreviewed selection: ${entry?.id}`)
  const url = resultPath(entry.id)
  return `<section id="${story.anchor}" data-shape="${story.shape}" class="chapter study ${i%2 ? 'reverse' : ''}" aria-labelledby="chapter-title-${i}">
    <div class="chapter-inner wrap">
      <div class="chapter-copy">
        <div class="study-meta"><a href="${areaPath(entry.area)}">${esc(entry.area)}</a>
          <time datetime="${entry.date}">${date(entry.date)}</time></div>
        <h2 id="chapter-title-${i}">${story.heading}</h2>
        <p>${esc(story.lead)}</p>
        <div class="chapter-links">
          ${link(url,'Read the result','arrow','button primary')}
          ${link(url+'#figure',story.action,'external','text-link')}
        </div>
      </div>
      ${mask(story.shape)}
    </div>
  </section>`
}

function exhibition({film:hasFilm,byId}) {
  return `${cover(hasFilm)}
  <div class="exhibition" id="discoveries">
    <div class="stage" aria-hidden="true">
      <div class="studio-light"></div>
      <canvas class="sculpture"></canvas>
    </div>
    <div class="chapters">
      ${renderList(studies,(story,i) => chapter(byId.get(story.key), story, i))}
    </div>
    <div class="stage-foot">${tools()}</div>
  </div>
  ${inspector()}${hasFilm ? film : ''}`
}

export function homePage(corpus) {
  const { entries, areas } = corpus
  const latest = [...entries].sort((a,b) => b.date.localeCompare(a.date)).slice(0,4)
  return {
    path: '/', className: 'home', title: 'Conjecture Lab', styles: ['home','cover'], scripts: ['exhibition'],
    description: 'Explore open mathematics by Jaime Nistal and OpenAI Codex through interactive figures, research papers, counterexamples and formal proofs in Lean.',
    structured: { '@type': 'WebSite', name: 'Conjecture Lab', url: origin + '/', author: { '@type': 'Person', name: 'Jaime Nistal', url: 'https://nist.al/' } },
    body: `${exhibition(corpus)}
    <section class="field-section" id="fields"><div class="wrap field-layout">
      <div class="field-heading">
        <div class="eyebrow cue">${entries.length} entries in ${areas.length} fields</div>
        <h2>Research <i>index</i></h2>
        <p>Follow a question from its original statement to the paper, proof and verification record.</p>
        ${link('/catalogue/', 'Browse the catalogue', 'arrow', 'text-link')}
      </div>
      <div class="field-index">
        ${renderList(areas, (a, i) => `<a href="${areaPath(a)}">
          <span class="ordinal">${numeral(i+1)}</span><span>${esc(a)}</span>
          <span class="field-count">${entries.filter(e => e.area === a).length}</span>${icon('arrow',24)}
        </a>`)}
      </div>
    </div></section>
    <section class="wrap latest">
      ${sectionHead('Latest research', '/catalogue/?sort=newest', 'All recent work')}
      <div class="latest-rows">${renderList(latest, e => `<a href="${resultPath(e.id)}">
        <time datetime="${e.date}">${date(e.date)}</time>
        <h3>${esc(e.shortTitle)}</h3>
        <span>${esc(e.statusLabel)}</span>${icon('arrow',23)}</a>`)}
      </div>
    </section>
    <section class="lab-feature">
      <a href="/notebooks/hutter-prize/">
        <div class="type-art" aria-hidden="true">${compressionPattern()}</div>
        <div class="lab-feature-copy">
          <div class="eyebrow cue">Hutter Prize notebook</div>
          <h2>A smaller model,<br><i>a longer message</i></h2>
          <p>Why shrinking a compressor’s neural network made a sample of Wikipedia take more space.</p>
          <span class="text-link">Read the experiment ${icon('arrow')}</span>
        </div>
      </a>
    </section>`,
  }
}

// The type on the notebook cover follows a pair of overlapping waves.
export function compressionPattern() {
  const bits = '0100101001010101101010011011001011'
  return `<svg viewBox="0 0 600 340" aria-hidden="true" preserveAspectRatio="xMidYMid slice">${
    Array.from({length:42},(_,i) => {
      const row = Array.from({length:76},(_,j) => bits[(i*i + j*7 + Math.floor(j/5)*i) % bits.length]).join(' ')
      const start = i * 6 + 46
      return `<path id="wave-${i}" d="M-50 ${start}C160 ${start+160-i*4} 340 ${start-340+i*8} 680 ${start+30}" fill="none"/>
        <text fill="currentColor" font-size="7.5" opacity="${(.32+.26*(1+Math.cos(.25*i))).toFixed(2)}"><textPath href="#wave-${i}">${row}</textPath></text>`
    }).join('')
  }</svg>`
}
