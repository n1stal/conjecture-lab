import { copyFileSync, cpSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { basename, dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import sharp from 'sharp'
import { loadCorpus } from './lib/corpus.mjs'
import { escape as esc, origin, renderList, resultPath, mark } from './lib/html.mjs'
import { layout } from './lib/layout.mjs'
import { homePage } from './lib/home.mjs'
import { figuresPage, notebooksPage } from './lib/library.mjs'
import { cataloguePage } from './lib/index-page.mjs'
import { readerPage } from './lib/reader.mjs'
import { aboutPage, missingPage } from './lib/about.mjs'
import { renderStudy } from './compression/index.mjs'

process.chdir(fileURLToPath(new URL('.', import.meta.url)))
const corpus = loadCorpus()
const { entries } = corpus
corpus.byId = new Map(entries.map(e => [e.id, e]))
corpus.film = existsSync('public/film.mp4')
for (const file of readdirSync('essays').filter(f => f.endsWith('.json'))) {
  const entry = corpus.byId.get(file.slice(0,-5))
  if (!entry) throw Error('Missing publication for essay ' + file)
  entry.essay = JSON.parse(readFileSync(join('essays', file)))
}
const dir = 'dist'
rmSync(dir, { recursive:true, force:true })
cpSync('public', dir, { recursive:true })
function write(path, data) {
  const target = join(dir, path)
  mkdirSync(dirname(target), { recursive:true })
  writeFileSync(target, data)
}
write('.nojekyll', '')
write('CNAME', new URL(origin).hostname + '\n')
write('mark.svg', mark.replace('currentColor','#fdfbf4').replace(/(<svg[^>]*>)/,'$1<rect x="-21" y="-21" width="42" height="42" rx="8" fill="#141719" stroke="none"/>'))
await sharp('dist/mark.svg', { density: 400 }).resize(180,180).png().toFile('dist/apple-touch-icon.png')
await sharp('public/images/print-wide.webp').resize(1200,630).jpeg({ quality:90 }).toFile('dist/images/social.jpg')
await Promise.all(['prism','delta','bloom'].map(s => sharp(`public/images/${s}.webp`).resize(840).webp({quality:86}).toFile(`dist/images/${s}-small.webp`)))
for (const name of ['results.json','CITATIONS.bib','llms.txt','LICENSE']) {
  copyFileSync('../'+name, join(dir,name))
}
for (const { links } of entries) if (links.pdf) {
  const to = join(dir, links.pdf)
  mkdirSync(dirname(to), { recursive:true })
  copyFileSync('..'+links.pdf, to)
}

const fonts = {
  serif:['@fontsource-variable/newsreader','latin-standard-normal'],
  'serif-extended':['@fontsource-variable/newsreader','latin-ext-standard-normal'],
  italic:['@fontsource-variable/newsreader','latin-wght-italic'],
  sans:['@fontsource-variable/dm-sans','latin-wght-normal'],
  'sans-extended':['@fontsource-variable/dm-sans','latin-ext-wght-normal'],
  mono:['@fontsource/ibm-plex-mono','latin-400-normal'],
}
mkdirSync('dist/fonts', {recursive:true})
for (const [file, [pkg, subset]] of Object.entries(fonts)) {
  const prefix = 'node_modules/' + pkg
  copyFileSync(`${prefix}/files/${basename(pkg)}-${subset}.woff2`, `dist/fonts/${file}.woff2`)
  copyFileSync(prefix + '/LICENSE', `dist/fonts/${basename(pkg)}-LICENSE.txt`)
}

const pages = [
  homePage(corpus), cataloguePage(corpus), figuresPage(corpus), notebooksPage(corpus), aboutPage(corpus),
  { path:'/notebooks/hutter-prize/', title:'A smaller model, a longer message', className:'compression',
    description:'A Hutter Prize experiment on the cost of shrinking Brainfreeze, with measured results and interactive figures.',
    scripts:['study'], styles:['study'], body:renderStudy(corpus.revision) },
  ...corpus.areas.map(area => cataloguePage(corpus,area)),
  ...entries.map(entry => readerPage(entry,corpus)),
  missingPage,
]
const bundles = await build({
  entryPoints: [
    ...readdirSync('styles').filter(s => s.endsWith('.css')).map(s => 'styles/' + s),
    ...readdirSync('client').filter(s => s.endsWith('.mjs')).map(s => 'client/' + s),
    {in:'compression/client.mjs',out:'study'}, 'compression/study.css', 'figures/figures.css',
  ],
  bundle:true, format:'esm', minify:true, target:'es2022', external:['/fonts/*','/images/*'],
  entryNames:'[name]-[hash]', outdir:'dist/assets', metafile:true,
})
const assets = {}
for (const key of Object.keys(bundles.metafile.outputs)) {
  assets[basename(key).replace(/-[\dA-Z]{8}\./,'.')] = '/' + key.slice(5)
}
const seen = new Set()
for (const page of pages) {
  if (seen.has(page.path)) throw Error(`Duplicate path ${page.path}`)
  seen.add(page.path)
  const target = page.path.endsWith('/') ? page.path + 'index.html' : page.path
  write(target, layout(page, { ...corpus, assets }))
}

write('search.json', JSON.stringify([
  ...entries.map(e => ({
    id:e.id, title:e.shortTitle, summary:e.summary, area:e.area, statusLabel:e.statusLabel, url:resultPath(e.id),
    keywords:[e.id,e.title,e.problem !== e.title ? e.problem : '',e.essay?.title,e.essay?.deck,e.kind,...e.credits.map(c => c.name)].filter(Boolean).join(' '),
  })),
  { id:'notebook-hutter-prize', title:'A smaller model, a longer message', summary:'Hutter Prize experiments with Brainfreeze and enwik9.',
    area:'Compression', keywords:'Wikipedia', statusLabel:'Notebook', url:'/notebooks/hutter-prize/' },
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
console.log(`Wrote ${pages.length} pages. ${entries.length} records, ${corpus.counts.papers} primary manuscripts.`)
