import { test } from 'node:test'
import assert from 'node:assert/strict'
import worker from './worker.mjs'

const site = 'https://conjectures.nist.al'
const preview = 'https://conjectures-preview.example.org'

test('the origin stays authoritative for results and ordinary 404 responses', async t=>{
  const fetch=t.mock.method(globalThis,'fetch',async req=>new Response('Pages',{status:req.url.endsWith('/absent/')?404:200}))
  for (const [url,code] of [['/results/known/',200],['/absent/',404]]) {
    const res=await worker.fetch(new Request(site+url))
    assert.equal(res.status,code)
    assert.equal(await res.text(),'Pages')
    assert.match(res.headers.get('cache-control'),/must-revalidate/)
  }
  assert.equal(fetch.mock.callCount(),2)
})

test('asset rollover and a Pages outage can both reach the static build', async t=>{
  t.mock.method(globalThis,'fetch',async url=>{
    if (typeof url==='string') return new Response(url)
    return new Response(null,{status:url.url.endsWith('.js')?404:502})
  })
  assert.match(await (await worker.fetch(new Request(site+'/notebooks/'))).text(),/notebooks\/index\.html$/)
  const js=await worker.fetch(new Request(site+'/assets/old.js'))
  assert.match(js.headers.get('content-type'),/^application\/javascript/)
  assert.match(await js.text(),/\/assets\/old\.js$/)
})

test('the preview passes through byte ranges and preserves missing page status', async t=>{
  t.mock.method(globalThis,'fetch',async (url,{headers})=>{
    if(url.endsWith('/404.html')) return new Response('Missing')
    if(url.endsWith('/absent/index.html')) return new Response('',{status:404})
    assert.equal(headers.Range,'bytes=0-9')
    return new Response('0123456789',{status:206,headers:{'Content-Range':'bytes 0-9/36'}})
  })
  const film=await worker.fetch(new Request(preview+'/film.mp4',{headers:{Range:'bytes=0-9'}}))
  assert.equal(film.status,206)
  assert.equal(film.headers.get('content-type'),'video/mp4')
  assert.equal(film.headers.get('content-range'),'bytes 0-9/36')
  assert.equal(film.headers.get('x-robots-tag'),'noindex')
  const missing=await worker.fetch(new Request(preview+'/absent/'))
  assert.equal(missing.status,404)
  assert.equal(await missing.text(),'Missing')
})

test('HTTP redirects preserve a cited result and query string',async ()=>{
  const url=site+'/results/example/?from=article'
  const response=await worker.fetch(new Request(url.replace('https','http')))
  assert.equal(response.status,301)
  assert.equal(response.headers.get('location'),url)
})
