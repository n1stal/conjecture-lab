import { icon, link } from './html.mjs'

export function cover(hasFilm) {
  return `<section class="cover" id="opening" aria-labelledby="publication-title">
    <div class="cover-print" aria-hidden="true">
      <picture>
        <source media="(max-aspect-ratio: 73/100)" srcset="/images/print-tall.webp">
        <source media="(max-aspect-ratio: 13/10)" srcset="/images/print-square.webp">
        <img src="/images/print-wide.webp" alt="" width="1920" height="1152" fetchpriority="high">
      </picture>
      <canvas class="press"></canvas>
    </div>
    <div class="frontispiece">
      <h1 id="publication-title">Conjecture Lab</h1>
      <p>Jaime Nistal and OpenAI Codex investigate open questions in mathematics. This catalogue collects their proofs and counterexamples alongside the original problems and a record of how each result was checked.</p>
      <div class="cover-links">
        ${link('/catalogue/','Explore the catalogue','arrow','paper-button')}
        ${hasFilm ? `<a class="play-film" aria-haspopup="dialog" href="/film.mp4">${icon('play',15)}Watch film <span>0:36</span></a>` : ''}
      </div>
    </div>
    <div class="colophon">
      <a href="/results/klr-subunit-area-exact-leading/#figure" class="print-note"><span>Cover</span> Polynomial lemniscates ${icon('arrow',15)}</a>
      <a class="turn-page" href="#discoveries" aria-label="Scroll to explore">${icon('down',22)}</a>
      <a class="see-highlights" href="#discoveries">Selected results ${icon('down',15)}</a>
    </div>
  </section>`
}
