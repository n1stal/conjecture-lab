// Pin the optional static mirror to a published build commit.
const root = 'https://raw.githubusercontent.com/n1stal/conjecture-lab/BUILD_REV/'
const media = {
  html:'text/html; charset=utf-8', css:'text/css; charset=utf-8', js:'application/javascript; charset=utf-8',
  json:'application/json; charset=utf-8', xml:'application/xml', pdf:'application/pdf',
  bib:'text/plain; charset=utf-8', txt:'text/plain; charset=utf-8', woff2:'font/woff2',
  png:'image/png', jpg:'image/jpeg', svg:'image/svg+xml', webp:'image/webp',
}
const production = 'conjectures.nist.al'

function annotate(response, path) {
  const headers = response.headers
  headers.set('X-Content-Type-Options','nosniff')
  headers.set('Referrer-Policy','strict-origin-when-cross-origin')
  if (path.endsWith('/') || path.endsWith('.json') || path.endsWith('.html')) {
    headers.set('Cache-Control','public,max-age=0,must-revalidate')
  }
  return response
}

async function mirror(request,url) {
  const path = url.pathname
  if (!/^\/[A-Za-z0-9._/-]*$/.test(path) || path.includes('..') || path.includes('//')) {
    return new Response('Not found',{status:404})
  }
  if (!path.endsWith('/') && !path.includes('.')) {
    url.pathname += '/'
    return Response.redirect(url,308)
  }
  const file = path.slice(1)+(path.endsWith('/')?'index.html':'')
  const range = request.headers.get('Range')
  const serve = name => fetch(root+name,{
    method:request.method,
    headers:range && file===name ? { Range:range } : {},
    cf:{cacheEverything:true,cacheTtlByStatus:{'200-299':86400,'400-599':0}},
  })
  let response = await serve(file)
  const status = response.status
  if (status===404) response=await serve('404.html')
  if (status===416) return new Response(null,{status,headers:response.headers})
  if (!response.ok) return new Response('Unable to load research archive',{status:502})
  const headers=new Headers({
    'Content-Type':status===404 ? media.html : (media[file.split('.').pop()]||'application/octet-stream'),
    'Cache-Control':'public,max-age=60',
    'X-Robots-Tag':url.hostname===production && status===200 ? 'index,follow' : 'noindex',
  })
  for(const key of ['Content-Range','Content-Length','Accept-Ranges','ETag']) {
    if(response.headers.has(key)) headers.set(key,response.headers.get(key))
  }
  return annotate(new Response(response.body,{status,headers}),path)
}

export default {
  async fetch(request) {
    const url = new URL(request.url)
    if (/^\/film\.(mp4|webm|vtt)$/i.test(url.pathname)) {
      return new Response(null,{status:410,headers:{'Cache-Control':'no-store','X-Robots-Tag':'noindex'}})
    }
    if (url.pathname.startsWith('/.well-known/')) return fetch(request)
    if (url.protocol==='http:') {
      url.protocol='https:'
      return Response.redirect(url,301)
    }
    if (!['HEAD','GET'].includes(request.method)) return new Response(null,{status:405})
    if (url.hostname===production) {
      try {
        const current = await fetch(request)
        // Old HTML in an open tab may still reference the last build’s bundle.
        const stale = current.status===404 && url.pathname.startsWith('/assets/')
        if (current.status<500 && !stale) return annotate(new Response(current.body,current),url.pathname)
      } catch {
        // A transport failure also qualifies for the last good release.
      }
    }
    return mirror(request,url)
  },
}
