import { copyFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { basename, dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import sharp from 'sharp'
import { loadCorpus } from './lib/corpus.mjs'
import { escape as esc, origin, renderList, resultPath, mark } from './lib/html.mjs'
import { layout } from './lib/layout.mjs'
import { homePage } from './lib/home.mjs'
import { citationData, citationPath, citationSummary, citationsPage, citationTitle } from './lib/citations.mjs'
import { figuresPage, notebooksPage } from './lib/library.mjs'
import { cataloguePage } from './lib/index-page.mjs'
import { citationPage } from './lib/citation-page.mjs'
import { citationPath as referencePath, referenceData, registerPath } from './lib/reference-index.mjs'
import { paperContents } from './lib/paper-contents.mjs'
import { proofNotes, readingNotes } from './lib/guide.mjs'
import { readerPage } from './lib/reader.mjs'
import { aboutPage, missingPage } from './lib/about.mjs'
import { renderStudy } from './compression/index.mjs'
import { pairedStudy, route as pairPath, title as pairTitle, summary as pairSummary } from './compression/storage/index.mjs'
import { makeRings, paint, project } from './compression/storage/drawing.mjs'
import { createCanvas } from '@napi-rs/canvas'
import { makeCards } from './art/social.mjs'
import { visualProof, path as gamePath, title as gameTitle, summary as gameSummary } from './visual/page.mjs'
import { initial, paintModel } from './visual/directions.mjs'

process.chdir(fileURLToPath(new URL('.', import.meta.url)))
const corpus = loadCorpus()
const { entries } = corpus
corpus.byId = new Map(entries.map(e => [e.id, e]))
for (const entry of entries) {
  if (entry.links.pdf) entry.contents = paperContents(entry.id, readFileSync('..' + entry.links.pdf))
}
for (const file of readdirSync('essays').filter(f => f.endsWith('.json'))) {
  const entry = corpus.byId.get(file.slice(0,-5))
  if (!entry) throw Error('Missing publication for essay ' + file)
  entry.essay = JSON.parse(readFileSync(join('essays', file)))
}
// Only switch the local preview to the new edition after the last page is ready.
const dir = mkdtempSync('.edition-')
process.once('exit', () => rmSync(dir, { recursive:true, force:true }))
cpSync('public', dir, { recursive:true })
function write(path, data) {
  const target = join(dir, path)
  mkdirSync(dirname(target), { recursive:true })
  writeFileSync(target, data)
}
write('.nojekyll', '')
write('CNAME', new URL(origin).hostname + '\n')
write('mark.svg', mark.replace('currentColor','#fdfbf4').replace(/(<svg[^>]*>)/,'$1<rect x="-21" y="-21" width="42" height="42" rx="8" fill="#141719" stroke="none"/>'))
await sharp(join(dir,'mark.svg'), { density: 400 }).resize(180,180).png().toFile(join(dir,'apple-touch-icon.png'))
for (const name of ['results.json','CITATIONS.bib','llms.txt','LICENSE']) {
  copyFileSync('../'+name, join(dir,name))
}
for (const { links } of entries) if (links.pdf) {
  const to = join(dir, links.pdf)
  mkdirSync(dirname(to), { recursive:true })
  copyFileSync('..'+links.pdf, to)
}

// Keep the PDF engine outside the main bundles. Browsers request it only
// when a reader opens the paper. Keep the upstream notices on both files.
const renderer = {}
for (const [kind, name] of [['api','pdf'],['worker','pdf.worker']]) {
  const lib = readFileSync(`node_modules/pdfjs-dist/build/${name}.min.mjs`)
  const hash = createHash('sha256').update(lib).digest('hex').slice(0,16)
  const path = `assets/${name}-${hash}.js`
  write(path,lib)
  renderer[kind] = '/' + path
}
copyFileSync('node_modules/pdfjs-dist/LICENSE', join(dir,'assets/pdfjs-LICENSE.txt'))
for (const entry of entries) {
  entry.notes = entry.links.pdf ? readingNotes(entry.id, entry.contents) : proofNotes(entry)
  if (entry.notes && entry.links.pdf) entry.renderer = renderer
}

const fonts = {
  serif:['@fontsource-variable/newsreader','latin-standard-normal'],
  'serif-extended':['@fontsource-variable/newsreader','latin-ext-standard-normal'],
  italic:['@fontsource-variable/newsreader','latin-wght-italic'],
  sans:['@fontsource-variable/dm-sans','latin-wght-normal'],
  'sans-extended':['@fontsource-variable/dm-sans','latin-ext-wght-normal'],
  mono:['@fontsource/ibm-plex-mono','latin-400-normal'],
  greek:['@fontsource/noto-serif','greek-400-normal'],
  symbols:['@fontsource/noto-serif','latin-400-normal'],
}
mkdirSync(join(dir,'fonts'), {recursive:true})
for (const [file, [pkg, subset]] of Object.entries(fonts)) {
  const prefix = 'node_modules/' + pkg
  copyFileSync(`${prefix}/files/${basename(pkg)}-${subset}.woff2`, `${dir}/fonts/${file}.woff2`)
  copyFileSync(prefix + '/LICENSE', `${dir}/fonts/${basename(pkg)}-LICENSE.txt`)
}

// Use the very same projection for the script-free printed pair of rings.
const plate = createCanvas(1200,1200)
paint(plate.getContext('2d'), project(makeRings()), plate.width)
const print = sharp(await plate.encode('png'))
write('images/model-in-duplicate.webp',await print.clone().flatten({background:'#f9f8f3'}).webp({quality:86}).toBuffer())
for (const size of [360,760]) {
  const thumb=print.clone().resize(size).flatten({background:'#eeede5'})
  write(`images/pair-${size}.webp`,await thumb.webp({quality:84}).toBuffer())
}

// The same rays and camera supply the unenhanced and interactive editions.
const cube = createCanvas(1440,1440)
paintModel(cube.getContext('2d'), initial, cube.width)
const directions = sharp(await cube.encode('png'))
write('images/questions.webp',await directions.clone().webp({quality:91}).toBuffer())
write('images/questions-small.webp',await directions.clone().resize(420).webp({quality:88}).toBuffer())

const references = citationData(corpus)
write(registerPath.slice(1), JSON.stringify(referenceData(corpus.citationIndex), null, 2) + '\n')
write('citations.json', JSON.stringify(references, null, 2) + '\n')
const pages = [
  homePage(corpus), cataloguePage(corpus), figuresPage(corpus), notebooksPage(corpus), aboutPage(corpus),
  citationsPage(references), citationPage(corpus),
  { path:'/notebooks/hutter-prize/', title:'A smaller model, a longer message', className:'compression',
    description:'A Hutter Prize experiment on the cost of shrinking Brainfreeze, with measured results and interactive figures.',
    scripts:['study'], styles:['study'], body:renderStudy(corpus.revision) },
  pairedStudy(corpus.revision), visualProof(corpus),
  ...corpus.areas.map(area => cataloguePage(corpus,area)),
  ...entries.map(entry => readerPage(entry,corpus)),
  missingPage,
]
const bundles = await build({
  entryPoints: [
    ...readdirSync('styles').filter(s => s.endsWith('.css') && s!=='guide.css').map(s => 'styles/' + s),
    ...readdirSync('client').filter(s => s.endsWith('.mjs') && s!=='paper-links.mjs').map(s => 'client/' + s),
    {in:'visual/client.mjs',out:'argument'}, 'visual/argument.css',
    {in:'compression/client.mjs',out:'study'}, 'compression/study.css', 'figures/figures.css',
    {in:'compression/storage/client.mjs',out:'paired'}, 'compression/storage/paired.css',
  ],
  bundle:true, format:'esm', minify:true, target:'es2022', external:['/fonts/*','/images/*'],
  entryNames:'[name]-[hash]', outdir:join(dir,'assets'), metafile:true,
})
const assets = {}
for (const key of Object.keys(bundles.metafile.outputs)) {
  assets[basename(key).replace(/-[\dA-Z]{8}\./,'.')] = '/' + key.slice(dir.length + 1)
}
const card = await makeCards(dir)
const seen = new Set()
for (const page of pages) {
  if (seen.has(page.path)) throw Error(`Duplicate path ${page.path}`)
  seen.add(page.path)
  const target = page.path.endsWith('/') ? page.path + 'index.html' : page.path
  if (page !== missingPage) {
    const { image, bytes, imageAlt } = card(page)
    write(image, bytes)
    Object.assign(page, { image, imageAlt })
  }
  write(target, layout(page, { ...corpus, assets }))
}

write('search.json', JSON.stringify([
  ...entries.map(e => ({
    id:e.id, title:e.shortTitle, summary:e.summary, area:e.area, statusLabel:e.statusLabel, url:resultPath(e.id),
    keywords:[e.id,e.title,e.problem !== e.title ? e.problem : '',e.essay?.title,e.essay?.deck,e.kind,...e.credits.map(c => c.name)].filter(Boolean).join(' '),
  })),
  { id:'citation-index', title:'Citations', summary:'All papers, manuscripts, reference articles, proofs and discussions.',
    keywords:'references cited by acknowledgements MathWorld GitHub', area:'Catalogue', statusLabel:'Full index', url:referencePath },
  { id:'citations', title:citationTitle, summary:citationSummary, area:'Research',
    keywords:'references citations Wolfram MathWorld follow-up Open Quantum Problems AI Proof Watch', statusLabel:'References', url:citationPath },
  { id:'bell-game', title:gameTitle, summary:gameSummary, area:'Quantum information',
    keywords:'Bell game graph entanglement nonlocal magic square color facet equality', statusLabel:'Illustrated argument', url:gamePath },
  { id:'notebook-hutter-prize', title:'A smaller model, a longer message', summary:'Hutter Prize experiments with Brainfreeze and enwik9.',
    area:'Compression', keywords:'Wikipedia', statusLabel:'Notebook', url:'/notebooks/hutter-prize/' },
  { id:'notebook-two-copies', title:pairTitle, summary:pairSummary, area:'Compression',
    keywords:'Hutter Prize Wikipedia enwik9 weights storage lossless repacking', statusLabel:'Notebook', url:pairPath },
  ...[...corpus.notebooks, ...corpus.notebookArchive.items].map(n => ({
    id:n.id, title:n.title, summary:n.summary, area:n.area ?? 'Research', keywords:'', statusLabel:'Notebook', url:n.url,
  })),
]))
write('robots.txt', `User-agent: *\nAllow: /\nSitemap: ${origin}/sitemap.xml\n`)
write('sitemap.xml', `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
${renderList(pages.filter(p=>p !== missingPage), p => `<url><loc>${origin}${p.path}</loc></url>\n`)}
</urlset>`)
write('feed.xml', `<?xml version="1.0" encoding="UTF-8"?>
<rss version="2.0"><channel><title>Conjecture Lab</title><link>${origin}/</link><description>New proofs and preprints from Conjecture Lab</description>
${renderList([...entries].sort((a,b) => b.date.localeCompare(a.date)).slice(0,40), e => {
  const url = origin + resultPath(e.id)
  return `<item><title>${esc(e.title)}</title><link>${url}</link><guid>${url}</guid><pubDate>${new Date(e.date).toUTCString()}</pubDate><description>${esc(e.summary)} (${esc(e.statusLabel)})</description></item>`
})}</channel></rss>`)
const previous = dir + '-old'
if (existsSync('dist')) renameSync('dist', previous)
try {
  renameSync(dir, 'dist')
} catch (error) {
  if (existsSync(previous)) renameSync(previous, 'dist')
  throw error
}
rmSync(previous, { recursive:true, force:true })
console.log(`Wrote ${pages.length} pages. ${entries.length} records, ${corpus.counts.papers} primary manuscripts.`)
