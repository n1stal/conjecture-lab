import { escape as esc, origin, renderList, icon, sectionHead, resultPath, numeral, date, link, areaPath } from './html.mjs'
import { figureIds } from '../figures/index.mjs'

const front = [
  ['outcome-equality-bell-facet','prism'],
  ['amnesiac-flooding','delta'],
  ['klr-subunit-area-exact-leading','bloom'],
]
export const covers = new Map([
  ...front, ['quantum-mass-production', 'sphere'], ['hare-sidorov-pisot', 'mountain'],
  ['witt-euler-centralizer', 'chalk'],
])

// In the first illustration the four unit vectors are the four answer labels.
// The other two show the graph with four sources and the equally spaced roots.
function drawing(name) {
  const tau = Math.PI * 2
  const lines = []
  const dots = []
  const point = (x, y, r = 3) => dots.push(`<circle cx="${x}" cy="${y}" r="${r}"/>`)
  const segment = ([x, y], [a, b]) => lines.push(`<path d="M${x} ${y}L${a} ${b}"/>`)
  if (name === 'prism') {
    for (let i = 0; i < 4; i++) {
      const t = (i - 1.5) * .145
      const x = 420 + 200 * Math.cos(t), y = 206 + 200 * Math.sin(t)
      segment([402,206], [x, y])
      point(x, y)
    }
    point(402,206,5)
    lines.push('<circle cx="402" cy="206" r="52" stroke-dasharray="3 5"/>')
  } else if (name === 'delta') {
    let last
    for (let i = 0; i < 4; i++) {
      const y = 266 - 42*i, x = 74 + 132*i
      const apex = [x+48, y-41]
      for (let j = 0; j < 5; j++) {
        const node = [x + 24 * j, y]
        if (last) segment(last, node)
        if (j >= 1 && j <= 3) segment(node, apex)
        point(...node, j === 2 ? 6 : 3.5)
        last = node
      }
      point(...apex)
    }
  } else {
    lines.push('<circle cx="320" cy="180" r="121" stroke-dasharray="2 5"/>')
    for (let i = 0; i < 10; i++) {
      const t = tau * i / 10
      const p = [320 + 121 * Math.cos(t), 180 + 121 * Math.sin(t)]
      point(...p, 4)
      // Parametrize the boundary of each component of |z^10 - 1| < .94.
      const petal = Array.from({length:101},(_, j) => {
        const a = tau*j/100, x = 1+.94*Math.cos(a), y = .94*Math.sin(a)
        const r = 121*Math.hypot(x,y)**.1, angle = t + Math.atan2(y,x)/10
        return [(320+r*Math.cos(angle)).toFixed(2),(180+r*Math.sin(angle)).toFixed(2)].join(' ')
      })
      lines.push(`<path d="M${petal.join('L')}Z"/>`)
    }
  }
  return `<svg class="cover-lines" viewBox="0 0 640 360" aria-hidden="true"><g fill="none" stroke="currentColor" stroke-width="1.5">${lines.join('')}</g><g fill="currentColor">${dots.join('')}</g></svg>`
}

function cover(entry, photo, i) {
  if (!entry?.featured || !entry.essay) throw Error(`Unreviewed selection: ${entry?.id}`)
  return `<a class="highlight" href="${resultPath(entry.id)}">
    <div class="cover"><img src="/images/${photo}-small.webp" alt="" width="840" height="473">
      ${drawing(photo)}
    </div>
    <div class="highlight-content">
      <div class="eyebrow"><span class="index">${numeral(i+1)} /</span> ${esc(entry.area)}</div>
      <h3>${esc(entry.essay.title)} ${icon('arrow',23)}</h3>
      <p>${esc(entry.essay.deck)}</p>
    </div>
  </a>`
}

const film = `<dialog class="film" aria-label="Conjecture Lab short film">
  <button type="button" data-close aria-label="Close film">${icon('close',28)}</button>
  <div class="film-frame">
    <video controls playsinline preload="none" poster="/images/limb.webp" aria-label="What does a proof look like?">
      <source src="/film.mp4" type="video/mp4">
      <track kind="captions" label="English" src="/film.vtt" srclang="en">
    </video>
    <a href="/about/#film">Read the film transcript ${icon('arrow',16)}</a>
  </div>
</dialog>`

function opening(withFilm) {
  return `<section class="opening" aria-labelledby="publication-title">
    <div class="sky" aria-hidden="true">
      <img class="horizon" src="/images/limb.webp" alt="" width="1942" height="809" fetchpriority="high">
      <canvas class="orbits"></canvas>
    </div>
    <div class="wrap opening-inner">
      <div class="opening-copy">
        <h1 id="publication-title">Conjecture Lab</h1>
        <p>Open mathematical research by Jaime Nistal and OpenAI Codex. From the first question to the proof.</p>
        <div class="opening-links">
          ${link('/catalogue/','Explore catalogue','arrow','button primary')}
          ${withFilm ? `<a class="play-film" href="/film.mp4"><span class="play-disc">${icon('play',15)}</span>Watch film<span class="duration">0:36</span></a>` : link('/figures/', 'View figures', 'arrow','text-link')}
        </div>
      </div>
      <button class="motion-control script-only" type="button" aria-label="Pause orbit animation">${icon('pause',15)}${icon('play',15)}</button>
    </div>
  </section>${withFilm ? film : ''}`
}

export function homePage(corpus) {
  const { entries, byId, areas } = corpus
  const latest = [...entries].sort((a,b) => b.date.localeCompare(a.date)).slice(0,4)
  return {
    path: '/', className: 'home', title: 'Conjecture Lab', styles: ['home'], scripts: ['sky'],
    description: 'Explore open mathematics by Jaime Nistal and OpenAI Codex through interactive figures, research papers, counterexamples and formal proofs in Lean.',
    structured: { '@type': 'WebSite', name: 'Conjecture Lab', url: origin + '/', author: { '@type': 'Person', name: 'Jaime Nistal', url: 'https://nist.al/' } },
    body: `${opening(corpus.film)}
    <section class="wrap home-section highlights" id="discoveries">
      ${sectionHead('Selected discoveries', '/catalogue/', 'View all research')}
      <div class="highlights-grid">
        ${renderList(front, ([key,image],i) => cover(byId.get(key), image, i))}
      </div>
    </section>
    <section class="field-section"><div class="wrap field-layout">
      <div class="field-heading">
        <h2>Fields of study</h2>
        <p>Browse the research by subject, from the structure of sets to the limits of quantum theory.</p>
        ${link('/figures/', `Explore ${figureIds.length} interactive figures`, 'arrow', 'text-link')}
      </div>
      <div class="field-index">
        ${renderList(areas, (a, i) => `<a href="${areaPath(a)}">
          <span class="ordinal">${numeral(i+1)}</span><span>${esc(a)}</span>
          <span class="field-count">${entries.filter(e => e.area === a).length}</span>${icon('arrow',24)}
        </a>`)}
      </div>
    </div></section>
    <section class="wrap home-section latest">
      ${sectionHead('Latest research', '/catalogue/?sort=newest', 'All recent work')}
      <div class="latest-rows">${renderList(latest, e => `<a href="${resultPath(e.id)}">
        <time datetime="${e.date}">${date(e.date)}</time>
        <h3>${esc(e.shortTitle)}</h3>
        <span>${esc(e.statusLabel)}</span>${icon('arrow',23)}</a>`)}
      </div>
    </section>
    <div class="wrap lab-feature">
      <a href="/notebooks/hutter-prize/">
        <div class="type-art" aria-hidden="true">${compressionPattern()}</div>
        <div class="lab-feature-copy"><div class="eyebrow">Research notebook &nbsp; / &nbsp; Hutter Prize</div>
          <h2>A smaller model, a longer message</h2>
          <p>Why shrinking a compressor’s neural network made a sample of Wikipedia take more space.</p>
          <span class="text-link">Read the experiment ${icon('arrow')}</span>
        </div>
      </a>
    </div>`,
  }
}

export function compressionPattern() {
  const chars = '01·0010011100101011011010011'
  return `<svg viewBox="0 0 600 340" aria-hidden="true" preserveAspectRatio="xMidYMid slice">${
    Array.from({length:29}, (_, i) => {
      const row = Array.from({length:66},(_, j) => chars[(i*i + j*7 + Math.floor(j/5)*i) % chars.length]).join(' ')
      const x = -6 * (i % 3)
      return `<text x="${x}" y="${12*i+6}" fill="currentColor" font-size="12" opacity="${.3 + .28*(1+Math.sin(.44*i))}">${row}</text>`
    }).join('')
  }</svg>`
}
