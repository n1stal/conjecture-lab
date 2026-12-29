import { escape as esc, jsonLd, icon, link, mark, origin, renderList, repo } from './html.mjs'
import { citationPath } from './reference-index.mjs'

const navigation = [
  ['/catalogue/', 'Catalogue'],
  ['/figures/', 'Figures'],
  ['/notebooks/', 'Notebooks'],
  ['/about/', 'About'],
]
const brand = `<a href="/" class="brand" aria-label="Conjecture Lab home">${mark}<span>Conjecture Lab</span></a>`
const navLinks = path => renderList(navigation, ([href, label]) =>
  `<a href="${href}"${path === href ? ' aria-current="page"' : path === citationPath && href === '/catalogue/' ? ' aria-current="location"' : ''}>${label}</a>`)
function masthead(path) {
  const home = path === '/'
  return `<a class="skip" href="#main">Skip to content</a>
  <header class="masthead" id="top">
    <div class="wrap mast-inner">
      ${brand}
      <nav class="main-nav" aria-label="Main">${navLinks(path)}</nav>
      <div class="nav-tools">
        ${home ? `<button type="button" class="listen script-only" aria-pressed="false" aria-label="Sound off">
          <span class="levels" aria-hidden="true"><i></i><i></i><i></i><i></i><i></i><i></i><i></i></span>
          <span class="sound-caption">Sound off</span></button>
          <button type="button" class="motion-control round-tool script-only" aria-label="Pause motion">${icon('pause',14)}${icon('play',14)}</button>` : ''}
        <a href="/catalogue/#find" class="open-search" data-open-search aria-label="Search the lab">${icon('search',19)}<span>Search</span><kbd>/</kbd></a>
        <a href="/catalogue/?view=saved" class="nav-bookmark script-only" aria-label="Saved results" title="Saved results">${icon('save',20)}</a>
        <a href="${repo}" aria-label="GitHub repository" title="GitHub" class="nav-github">${icon('git',22)}</a>
        <button type="button" class="mobile-toggle script-only" aria-controls="mobile-nav" aria-label="Open menu" aria-expanded="false">${icon('menu',22)}${icon('close',22)}</button>
      </div>
    </div>
    <nav id="mobile-nav" aria-label="Menu" hidden>${navLinks(path)}
      <a href="/catalogue/?view=saved">Saved results</a>${link(repo,'GitHub')}</nav>
  </header>`
}

function footer(revision) {
  return `<footer class="footer"><div class="wrap">
    <div class="footer-body">
      <div class="footer-brand">${brand}<p>Research led by <a href="https://nist.al/">Jaime Nistal</a><br>with Codex from OpenAI.</p></div>
      <div><h2 class="eyebrow">Explore</h2>${navLinks('')}<a href="${citationPath}">Full citation index</a></div>
      <div><h2 class="eyebrow">Resources</h2>
        <a href="/citations/">Citations and follow-up work</a>
        <a href="/results.json">Result data</a><a href="/CITATIONS.bib">BibTeX</a>
        <a href="/llms.txt">Agent index</a><a href="/feed.xml">RSS feed</a>
      </div>
      <div><h2 class="eyebrow">Project</h2>
        ${link(repo,'GitHub')}${link(`${repo}/blob/main/docs/research-release-standard.md`,'Release standard')}
        ${link(`${repo}/blob/main/docs/provenance.md`,'Provenance')}${link(`${repo}/issues/new`,'Report a correction')}
      </div>
    </div>
    <div class="footer-bottom">
      <a href="${repo}/blob/main/LICENSE">Apache 2.0</a>
      <a href="${repo}/tree/${revision}" title="Open the published source revision">Revision ${revision.slice(0,8)}</a>
      ${link('#top','Back to top','up','text-link')}
    </div>
  </div></footer>`
}

const search = `<dialog class="search-panel" aria-label="Search Conjecture Lab">
  <form action="/catalogue/" class="search-form" role="search">
    ${icon('search',24)}
    <input name="q" type="search" aria-label="Search results, papers and notebooks" placeholder="Search results, papers, notebooks…" autofocus autocomplete="off" spellcheck="false">
    <button type="button" class="close-search" aria-label="Close search" data-close>${icon('close',22)}</button>
  </form>
  <div class="search-window">
    <p class="search-label eyebrow" role="status"></p>
    <div class="search-results"></div>
  </div>
  <div class="search-end"><span>↑ ↓ Navigate<span class="key-hint"> &nbsp; ↵ Open &nbsp; Esc Close</span></span>
    ${link('/catalogue/','Full catalogue','arrow','text-link')}</div>
</dialog>`

function citationTags(entry) {
  if (!entry?.links.pdf) return ''
  return `<meta name="citation_title" content="${esc(entry.title)}">
  <meta name="citation_author" content="Nistal, Jaime">
  <meta name="citation_publication_date" content="${entry.date.replaceAll('-', '/')}">
  <meta name="citation_pdf_url" content="${origin}${entry.links.pdf}">
  <meta name="citation_abstract_html_url" content="${origin}/results/${entry.id}/">
  <meta name="citation_language" content="en">`
}

export function layout(page, { revision, assets }) {
  const { path, title, description, body, entry, structured, image = '/images/social.jpg' } = page
  const home = path === '/'
  const label = esc(home ? 'Conjecture Lab — Open mathematical research' : title + ' · Conjecture Lab')
  const descriptionText = esc(description)
  const canonical = origin + path
  const styles = ['base', ...(page.styles ?? [])]
  const scripts = ['site', ...(page.scripts ?? [])]
  const asset = (key, ext) => {
    if (!assets[`${key}.${ext}`]) throw Error(`Missing ${key} on ${path}`)
    return assets[`${key}.${ext}`]
  }
  return `<!doctype html>
<html lang="en" class="no-js">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${label}</title>
  <meta name="description" content="${descriptionText}">
  <meta name="theme-color" content="${home ? '#142650' : '#f9f8f3'}">
  <link rel="canonical" href="${canonical}">
  <link rel="icon" type="image/svg+xml" href="/mark.svg">
  <link rel="apple-touch-icon" href="/apple-touch-icon.png">
  <link rel="alternate" type="application/rss+xml" title="Conjecture Lab" href="/feed.xml">
  ${home ? '<link rel="preload" as="font" type="font/woff2" crossorigin href="/fonts/italic.woff2">' : ''}
  <link rel="preload" as="font" type="font/woff2" crossorigin href="/fonts/serif.woff2">
  <link rel="preload" as="font" type="font/woff2" crossorigin href="/fonts/sans.woff2">
  ${renderList(styles, key => `<link rel="stylesheet" href="${asset(key,'css')}">`)}
  <meta property="og:type" content="${entry ? 'article' : 'website'}">
  <meta property="og:site_name" content="Conjecture Lab">
  <meta property="og:title" content="${label}">
  <meta property="og:description" content="${descriptionText}">
  <meta property="og:url" content="${canonical}">
  <meta property="og:image" content="${origin}${image}">
  <meta property="og:image:type" content="image/jpeg">
  <meta property="og:image:width" content="1200">
  <meta property="og:image:height" content="630">
  <meta property="og:image:alt" content="${esc(page.imageAlt ?? title)}">
  <meta name="twitter:card" content="summary_large_image">
  ${citationTags(entry)}
  ${structured ? jsonLd({ '@context': 'https://schema.org', ...structured }) : ''}
  ${path === '/404.html' ? '<meta name="robots" content="noindex">' : ''}
  <script>document.documentElement.className="js"</script>
  ${renderList(scripts, key => `<script type="module" src="${asset(key,'js')}"></script>`)}
</head>
<body class="${page.className ?? ''}">
${masthead(path)}
<main id="main">${body}</main>
${footer(revision)}
${search}
<div class="feedback" role="status" aria-atomic="true"></div>
</body></html>`
}
