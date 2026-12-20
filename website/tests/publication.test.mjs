import { test } from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readFileSync, readdirSync } from 'node:fs'
import { parse } from 'parse5'
import sharp from 'sharp'
import { loadCorpus } from '../lib/corpus.mjs'
import { origin, resultPath } from '../lib/html.mjs'

const root = new URL('../dist/', import.meta.url)
const read = file => readFileSync(new URL(file, root),'utf8')
function inspect(file) {
  const links = [], ids = new Set(), metadata = new Map(), errors = []
  const page = '/' + file.replace(/index\.html$/, '')
  let title = '', headings = 0, canonical
  const visit = node => {
    const attrs = Object.fromEntries((node.attrs ?? []).map(a => [a.name, a.value]))
    if (attrs.id) {
      assert(!ids.has(attrs.id), `Duplicate id ${attrs.id} in ${file}`)
      ids.add(attrs.id)
    }
    if (node.tagName === 'h1') headings++
    if (node.tagName === 'title' && node.namespaceURI.endsWith('xhtml')) title = node.childNodes[0]?.value
    if (attrs.rel === 'canonical') canonical = attrs.href
    if (node.tagName === 'meta') metadata.set(attrs.name ?? attrs.property, attrs.content)
    if (attrs.type === 'application/ld+json') JSON.parse(node.childNodes[0].value)
    if (node.tagName === 'img') assert('alt' in attrs, `Missing alt text in ${file}`)
    for (const target of [attrs.href, attrs.src, attrs.poster, attrs.action, attrs['data-src'], attrs['data-poster']]) {
      if (target === undefined) continue
      assert(target, `Empty URL in ${file}`)
      const u = new URL(target, origin + page)
      assert.equal(u.protocol, 'https:', target)
      if (u.origin === origin) links.push(u)
    }
    node.childNodes?.forEach(visit)
  }
  visit(parse(read(file), { onParseError: error => errors.push(error.code) }))
  assert.deepEqual(errors, [], file)
  assert.equal(headings, 1, page)
  assert.equal(canonical, origin + page)
  assert(title?.includes('Conjecture Lab'), page)
  assert(metadata.get('description'), page)
  return { page, links, ids, metadata }
}

test('published pages have unique IDs, valid HTML, working anchors, links and static assets', async t => {
  const files = new Set(readdirSync(root, {recursive:true}))
  const pages = Array.from(files).filter(f => f.endsWith('.html')).map(inspect)
  const byPath = new Map(pages.map(doc => [doc.page,doc]))
  const failures = []
  const cards = new Set()
  for (const { page, links, metadata } of pages) {
    const url = new URL(metadata.get('og:image'))
    assert.equal(url.origin, origin)
    if (page !== '/404.html') {
      assert(!cards.has(url.href), 'Duplicate share image for ' + page)
      cards.add(url.href)
      assert(metadata.get('og:image:alt').includes('Conjecture Lab'), page)
      if (page.startsWith('/results/')) {
        assert(metadata.get('og:image:alt').includes(metadata.get('og:title').split(' · ')[0]), page)
      }
      const card = await sharp(readFileSync(new URL(url.pathname.slice(1),root))).metadata()
      assert.equal(card.format, 'jpeg', page)
      assert.equal(card.width, 1200, page)
      assert.equal(card.height, 630, page)
      assert.equal(metadata.get('og:image:type'), 'image/jpeg')
      assert.equal(metadata.get('og:image:width'), String(card.width))
      assert.equal(metadata.get('og:image:height'), String(card.height))
      assert(!links.some(link => link.href === url.href), 'The browser should not need social artwork for ' + page)
    }
    for (const { pathname, hash } of links) {
      if (hash && !byPath.get(pathname)?.ids.has(decodeURIComponent(hash.slice(1)))) {
        failures.push(`${page} -> ${pathname}${hash}`)
      }
      if (!files.has(pathname.slice(1) + (pathname.endsWith('/') ? 'index.html' : ''))) {
        failures.push(`${page} -> ${pathname}`)
      }
    }
  }
  assert.deepEqual(failures.slice(0,20), [])
  const sitemap = read('sitemap.xml')
  const search = JSON.parse(read('search.json'))
  const searchIds = new Set(search.map(row => row.id))
  assert.equal(searchIds.size, search.length)
  const { entries } = loadCorpus()
  for (const entry of entries) {
    const url = resultPath(entry.id)
    const page = byPath.get(url)
    assert(page, entry.id)
    if (entry.editionNote) assert(read(url.slice(1)+'index.html').includes(entry.editionNote),entry.id)
    assert(sitemap.includes(`<loc>${origin}${url}</loc>`),url)
    assert(search.some(row => row.id === entry.id && row.url === url), url)
    if (entry.links.pdf) {
      assert.equal(page.metadata.get('citation_title'),entry.title)
      assert.equal(page.metadata.get('citation_pdf_url'),origin+entry.links.pdf)
      assert(existsSync(new URL(entry.links.pdf.slice(1),root)))
    } else assert(!page.metadata.has('citation_pdf_url'))
  }
  t.diagnostic(`${pages.length} pages, ${cards.size} share images, ${pages.reduce((n, d) => n + d.links.length,0)} internal references, ${search.length} search entries`)
})
