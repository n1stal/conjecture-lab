import index from '../data/reading-notes.json' with { type: 'json' }
import proofs from '../data/proof-notes.json' with { type: 'json' }
import { escape as esc, icon, link, numeral, renderList } from './html.mjs'

const sourceRoot = 'https://github.com/n1stal/conjecture-lab/blob/'
const int = (value, lo, hi) => Number.isSafeInteger(value) && value >= lo && value <= hi

// Each article has a small table of immutable source files. A reference is
// [file index, first line, last line, optional [[physical page, top, bottom]]]
// with the vertical positions in thousandths of the page, measured from its top.
export function readingNotes(id, contents, records = index) {
  if (!contents || !Object.hasOwn(records, id)) return null
  const { sha256, files, notes } = records[id]
  if (sha256 !== contents.sha256) return null
  return checkNotes(id, files, notes, contents)
}

export function proofNotes({ id, commit, track }, records = proofs) {
  if (track !== 'catalogue' || !commit || !Object.hasOwn(records, id)) return null
  const record = records[id]
  if (commit !== record.commit) return null
  return checkNotes(id, record.files, record.notes)
}

function checkNotes(id, files, notes, contents) {
  const require = test => {
    if (!test) throw new Error('Invalid reading guide for ' + id)
  }
  require(Array.isArray(notes) && notes.length && Array.isArray(files) && files.length)
  for (const [path,revision] of files) {
    require(/^[0-9a-f]{40}$/.test(revision) &&
      /^(?:Solution\.lean|[a-zA-Z0-9_.-]+(?:\/[a-zA-Z0-9_+(). -]+)+)$/.test(path) &&
      !path.split('/').some(part => part === '..' || part === '.'))
  }
  const names = new Set()
  return notes.map(({ title, sources }) => {
    require(typeof title === 'string' && title.trim() && title === title.trim() && !names.has(title))
    names.add(title)
    require(Array.isArray(sources) && sources.length)
    const citations = sources.map(([file,start,end,spots = []]) => {
      require(int(file,0,files.length-1) && int(start,1,1e6) && int(end,start,1e6))
      const [path,revision] = files[file]
      require(Array.isArray(spots))
      let previous = 0
      for (const [page,top,bottom] of spots) {
        require(contents && path === 'papers/' + id + '/paper.tex' && int(page,previous+1,contents.pages) &&
          int(top,0,999) && int(bottom,top+1,1000))
        previous = page
      }
      const code = path.split('/').map(encodeURIComponent).join('/')
      const lines = '#L' + start + (end === start ? '' : '-L' + end)
      const href = sourceRoot + revision + '/' + code + (path.endsWith('.md') ? '?plain=1' : '') + lines
      const label = (path === 'papers/' + id + '/paper.tex' ? 'Paper' :
        path.endsWith('/paper.tex') ? 'Related paper' :
        path.startsWith('catalogue/') ? 'Record' :
        path.endsWith('README.md') ? 'Release' :
        path.endsWith('.lean') ? path.split('/').pop() :
        /\/proof\.md$/i.test(path) ? 'Proof' : path.split('/').pop()) +
        (start === end ? ' line ' + start : ' lines ' + start + '–' + end)
      return { spots, label, href }
    })
    const spots = citations.flatMap(c => c.spots)
    return { title, citations, spots, page: spots[0]?.[0] }
  })
}

export function guideIndex({ notes, links }) {
  return `<ul class="guide-index">${renderList(notes, ({ title, citations, page, spots }, i) => `
    <li id="passage-${i+1}" class="guide-item">
      <a class="guide-line" href="${esc(page ? links.pdf + '#page=' + page : citations[0].href)}"
        ${page ? `data-passage="${i+1}" data-spots="${JSON.stringify(spots)}"` : ''}>
        <span class="guide-tag" aria-hidden="true">${numeral(i+1)}</span>
        <span class="guide-title">${esc(title)}</span>
        <span class="guide-page">${page ? 'p. ' + page : citations[0].href.includes('.lean#') ? 'Lean' : 'Source'} ${icon(page?'arrow':'external',16)}</span>
      </a>
      <details class="guide-sources">
        <summary>Source lines ${icon('chevron',13)}</summary>
        <div>${renderList(citations,c => link(c.href,c.label))}</div>
      </details>
    </li>`)}</ul>`
}

function control(key,label,content,cls='') {
  return `<button type="button" class="folio-button ${cls}" data-folio="${key}" title="${label}" aria-label="${label}">${content}</button>`
}

export function readingRoom(entry, title, status) {
  if (!entry.notes || !entry.renderer) return ''
  return `<dialog class="folio" aria-label="Paper reader" data-digest="${entry.contents.sha256}" data-pages="${entry.contents.pages}"
      data-file="${esc(entry.links.pdf)}" data-module="${entry.renderer.api}" data-worker="${entry.renderer.worker}">
    <div class="folio-frame">
      <header class="folio-head">
        <div class="folio-route">
          <button type="button" class="folio-toc" aria-expanded="true" aria-controls="reading-guide">
            ${icon('list',19)} <span>Guide</span></button>
          <button type="button" class="folio-return" hidden>${icon('left',16)} <span></span></button>
        </div>
        <div class="folio-label">${esc(title)}</div>
        <div class="folio-actions">
          <a class="folio-original" href="${esc(entry.links.pdf)}" target="_blank" rel="noopener">PDF ${icon('external',16)}</a>
          ${control('share','Copy link to this view',icon('link',18))}
          <button type="button" class="folio-button folio-close" data-close aria-label="Close paper reader" autofocus>${icon('close',21)}</button>
        </div>
      </header>
      <nav id="reading-guide" class="folio-menu" aria-label="Paper guide">
        <div class="eyebrow">${esc(status)}</div>
        <h2>${esc(title)}</h2>
        <p>${esc(entry.essay?.deck ?? entry.summary)}</p>
        <div class="folio-tabs">
          <button type="button" data-list="passages" aria-pressed="true">Passages</button>
          ${entry.contents.sections.length ? '<button type="button" data-list="contents" aria-pressed="false">Contents</button>' : ''}
        </div>
        <div class="folio-links"></div>
      </nav>
      <div class="folio-viewport" tabindex="0" role="region" aria-label="Manuscript page">
        <div class="folio-mat"><div class="folio-sheet"></div></div>
        <div class="folio-loading" role="status">Opening paper…</div>
        <div class="folio-error" hidden role="alert">
          <h2>The page could not be displayed.</h2>
          <p>${link(entry.links.pdf,'Open the original PDF','external','folio-original inline-link')}</p>
        </div>
      </div>
      <div class="folio-tools">
        <div class="folio-pages">
          ${control('previous','Previous page',icon('left',18))}
          <label>
            <input type="text" aria-label="Page number" inputmode="numeric" autocomplete="off" maxlength="4" value="1">
            <span aria-hidden="true"> / ${entry.contents.pages}</span>
          </label>
          ${control('next','Next page',icon('arrow',18))}
        </div>
        <div class="folio-focus" aria-live="polite" aria-atomic="true"></div>
        <div class="folio-zoom">
          ${control('out','Zoom out','−')}
          ${control('fit','Fit page width','Fit')}
          ${control('in','Zoom in','+')}
        </div>
      </div>
      <div class="folio-notice" role="status"></div>
    </div>
  </dialog>`
}
