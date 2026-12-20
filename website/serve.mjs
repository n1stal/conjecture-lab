import { createServer } from 'node:http'
import { createReadStream, statSync, watch } from 'node:fs'
import { spawnSync } from 'node:child_process'
import { extname, join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

process.chdir(fileURLToPath(new URL('.', import.meta.url)))
const port = Number(process.argv[process.argv.indexOf('--port') + 1]) || Number(process.env.PORT) || 4173
const dist = resolve('dist')
if (process.argv.includes('--watch')) {
  const build = () => spawnSync(process.execPath, ['build.mjs'], { stdio: 'inherit' })
  build()
  let timer
  for (const dir of ['art', 'client', 'styles', 'public', 'essays', 'lib', 'data', 'figures', 'compression', 'build.mjs']) {
    if (statSync(dir, { throwIfNoEntry: false })) watch(dir, { recursive: true }, () => {
      clearTimeout(timer)
      timer = setTimeout(build, 100)
    })
  }
}
const types = {
  '.html':'text/html', '.css':'text/css', '.js':'text/javascript', '.mjs':'text/javascript',
  '.json':'application/json', '.xml':'application/xml', '.woff2':'font/woff2', '.pdf':'application/pdf',
  '.svg':'image/svg+xml', '.png':'image/png', '.webp':'image/webp', '.webm':'video/webm',
  '.mp4':'video/mp4', '.vtt':'text/vtt', '.txt':'text/plain', '.bib':'text/plain',
}
createServer((req, res) => {
  let url, file
  try {
    url = new URL(req.url, 'http://localhost')
    file = join(dist, decodeURIComponent(url.pathname))
    if (relative(dist, file).startsWith('..')) throw Error()
  } catch {
    return res.writeHead(400).end()
  }
  if (statSync(file, { throwIfNoEntry: false })?.isDirectory()) {
    if (!url.pathname.endsWith('/')) return res.writeHead(301, { location: url.pathname + '/' + url.search }).end()
    file = join(file, 'index.html')
  }
  let info = statSync(file, { throwIfNoEntry: false })
  if (!info?.isFile()) {
    res.statusCode = 404
    file = join(dist, '404.html')
    info = statSync(file, { throwIfNoEntry: false })
    if (!info) return res.end('Run npm run build first.')
  }
  res.setHeader('content-type', types[extname(file)] || 'application/octet-stream')
  res.setHeader('cache-control', 'no-cache')
  res.setHeader('accept-ranges', 'bytes')
  const range = /^bytes=(\d+)-(\d*)$/.exec(req.headers.range || '')
  const start = range ? Number(range[1]) : 0
  const end = range?.[2] ? Math.min(Number(range[2]), info.size - 1) : info.size - 1
  if (range) {
    if (start > end) return res.writeHead(416, { 'content-range': 'bytes */' + info.size }).end()
    res.statusCode = 206
    res.setHeader('content-range', 'bytes ' + start + '-' + end + '/' + info.size)
  }
  res.setHeader('content-length', end - start + 1)
  if (req.method === 'HEAD' || !info.size) return res.end()
  const stream = createReadStream(file, { start, end })
  res.on('close', () => stream.destroy())
  stream.on('error', () => res.destroy()).pipe(res)
}).listen(port, '127.0.0.1', () => console.log('Local preview at http://127.0.0.1:' + port))
