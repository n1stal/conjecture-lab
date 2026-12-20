// Load the PDF engine and bytes only after a reader asks for a manuscript.
// All links in the article retain a native destination without JavaScript.
import { paperLinks } from './paper-links.mjs'

const dialog = document.querySelector('.folio')
if (dialog?.showModal && window.crypto?.subtle) install(dialog)

function install(dialog) {
  const $ = sel => dialog.querySelector(sel)
  const button = key => $(`[data-folio="${key}"]`)
  const viewport = $('.folio-viewport')
  const sheet = $('.folio-sheet')
  const panel = $('.folio-menu')
  const list = $('.folio-links')
  const tabs = [...dialog.querySelectorAll('[data-list]')]
  const toc = $('.folio-toc')
  const back = $('.folio-return')
  const trail = []
  const loading = $('.folio-loading')
  const error = $('.folio-error')
  const field = $('.folio-pages input')
  const label = $('.folio-focus')
  const notice = $('.folio-notice')
  const originals = [...dialog.querySelectorAll('.folio-original')]
  const total = Number(dialog.dataset.pages)
  const narrow = matchMedia('(max-width: 840px)')
  const source = document.querySelector('.reader-content .guide-index')
  const contents = document.querySelector('.paper-contents ol')
  const links = [...source.querySelectorAll('[data-passage]')]
  const notes = new Map(links.map(a => [a.dataset.passage, {
    title: a.querySelector('.guide-title').textContent,
    spots: JSON.parse(a.dataset.spots),
    element:a,
  }]))
  const article = document.querySelector('.reader-article')
  const primary = article.querySelector('.reader-open a')
  const jump = [...(contents?.querySelectorAll('a') ?? [])]
  let doc, controller, loadingTask, renderTask, textLayer, returnTo, generation=0
  let scale=1, page=1, active=null, mode='passages', width=0, timer, copyTimer, offset=null
  function hash() {
    if (!active) return '#paper-page-'+page
    const first=notes.get(active).spots[0][0]
    return '#passage-'+active+(first===page ? '' : '-page-'+page)
  }
  const pageOf = a => Number(a.hash.replace('#page=',''))
  const updateHash = () => history.replaceState(history.state,'',hash())
  const focused = a => active && a.dataset.passage === active

  function select(key) {
    mode = key === 'contents' && contents ? 'contents' : 'passages'
    for (const tab of tabs) tab.setAttribute('aria-pressed',String(tab.dataset.list===mode))
    const clone = (mode==='passages' ? source : contents).cloneNode(true)
    for (const component of clone.querySelectorAll('[id]')) component.removeAttribute('id')
    for (const a of clone.querySelectorAll('a[aria-haspopup]')) a.removeAttribute('aria-haspopup')
    for (const a of clone.querySelectorAll('a[data-passage]')) {
      const { spots }=notes.get(a.dataset.passage)
      const pages=[...new Set(spots.map(([n])=>n))].sort((a,b)=>a-b)
      if (pages.length<2) continue
      const row=document.createElement('div')
      row.className='folio-cross'
      row.textContent='Pages'
      for (const p of pages) {
        const goto=document.createElement('button')
        goto.type='button'
        goto.dataset.cross=p
        goto.textContent=p
        goto.setAttribute('aria-label','View passage on page '+p)
        row.appendChild(goto)
      }
      a.after(row)
    }
    for (const details of clone.querySelectorAll('details')) {
      details.open=false
      for (const link of details.querySelectorAll('a')) {
        link.target='_blank'
        link.rel='noopener'
      }
    }
    clone.dataset.mode=mode
    list.replaceChildren(clone)
    selectRow(true)
  }

  function selectRow(reveal=false) {
    const rows=[...list.querySelectorAll('.guide-line, [data-mode="contents"] a')]
    const hit=mode==='passages' ? rows.find(focused) : rows.filter(a=>pageOf(a)<=page).at(-1)
    for (const a of rows) {
      if (a===hit) a.setAttribute('aria-current','location')
      else a.removeAttribute('aria-current')
    }
    for (const link of list.querySelectorAll('[data-cross]')) {
      if (Number(link.dataset.cross)===page && hit?.nextElementSibling===link.parentElement) {
        link.setAttribute('aria-current','page')
      } else link.removeAttribute('aria-current')
    }
    if (reveal && hit && !panel.hidden) {
      const row=hit.getBoundingClientRect()
      const bounds=panel.getBoundingClientRect()
      if (row.bottom>bounds.bottom || row.top<bounds.top) panel.scrollTop+=row.top-bounds.top-20
    }
  }

  function menu(show) {
    toc.setAttribute('aria-expanded',String(show))
    panel.hidden=!show
    dialog.classList.toggle('has-menu',show)
    viewport.inert=narrow.matches && show
    $('.folio-tools').inert=narrow.matches && show
    if (show) selectRow(true)
  }

  function ui(reveal=true) {
    back.hidden=!trail.length
    if (trail.length) {
      back.setAttribute('aria-label','Return to page '+trail.at(-1).page)
      back.querySelector('span').textContent='p. '+trail.at(-1).page
    }
    field.value=page
    button('previous').disabled=page===1
    button('next').disabled=page===total
    button('out').disabled=scale<=.65
    button('in').disabled=scale>=3
    button('fit').textContent=scale===1?'Fit':Math.round(scale*100)+'%'
    for (const a of originals) a.href=dialog.dataset.file+'#page='+page
    const here=notes.get(active)
    label.textContent=here ? here.title : 'Page '+page+' of '+total
    label.title=label.textContent
    selectRow(reveal)
  }

  async function load(signal) {
    const [library,result]=await Promise.all([
      import(dialog.dataset.module),
      fetch(dialog.dataset.file,{signal}),
    ])
    if (!result.ok) throw Error('Could not fetch paper')
    const data=new Uint8Array(await result.arrayBuffer())
    const digest=new Uint8Array(await crypto.subtle.digest('SHA-256',data))
    const value=Array.from(digest,byte=>byte.toString(16).padStart(2,'0')).join('')
    if (signal.aborted) return
    if (value!==dialog.dataset.digest) throw Error('The edition has changed')
    library.GlobalWorkerOptions.workerSrc=dialog.dataset.worker
    loadingTask=library.getDocument({
      data, isEvalSupported:false, useWasm:false, disableWorkerRendering:true,
      enableXfa:false, useSystemFonts:true,
    })
    const pdf=await loadingTask.promise
    if (pdf.numPages!==total) throw Error('Unexpected page count')
    return { library, pdf }
  }

  function cancel() {
    renderTask?.cancel()
    textLayer?.cancel()
    renderTask=textLayer=null
    return ++generation
  }

  async function paint(how='start') {
    if (!dialog.open || !viewport.clientWidth || viewport.inert) return
    const oldPage=Number(sheet.dataset.page)
    const previous=sheet.getBoundingClientRect()
    const frame=viewport.getBoundingClientRect()
    const oldX=(frame.left+frame.width/2-previous.left)/(previous.width||1)
    const oldY=(frame.top+frame.height/2-previous.top)/(previous.height||1)
    const serial=cancel()
    const wanted=page
    const requestScale=scale
    const keep=how==='keep' && oldPage===page && sheet.style.visibility==='visible'
    width=viewport.clientWidth
    sheet.setAttribute('aria-busy','true')
    if (!keep) {
      loading.hidden=false
      sheet.style.visibility='hidden'
    }
    error.hidden=true
    try {
      const record=await doc
      if (serial!==generation || !record) return
      const { library, pdf }=record
      const pageObject=await pdf.getPage(wanted)
      if (serial!==generation) return
      const natural=pageObject.getViewport({ scale:1 })
      const fit=Math.min(860,Math.max(1,width-(narrow.matches ? 16 : 68)))
      const cssWidth=Math.round(fit*requestScale)
      const view=pageObject.getViewport({scale:cssWidth/natural.width})
      const dpr=Math.min(Math.max(devicePixelRatio||1,1.5),2.5,
        Math.sqrt(9e6/(view.width*view.height)),4096/Math.max(view.width,view.height))
      const canvas=document.createElement('canvas')
      canvas.width=Math.ceil(view.width*dpr)
      canvas.height=Math.ceil(view.height*dpr)
      canvas.setAttribute('aria-hidden','true')
      renderTask=pageObject.render({canvas,viewport:view,transform:[dpr,0,0,dpr,0,0]})
      await renderTask.promise
      if (serial!==generation) return
      renderTask=null
      const text=document.createElement('div')
      text.className='textLayer'
      text.style.setProperty('--total-scale-factor',String(view.scale))
      text.setAttribute('role','group')
      text.setAttribute('aria-label','Page '+wanted+' of '+total)
      const markers=[]
      let dest
      for (const [p,start,end] of notes.get(active)?.spots ?? []) {
        if (p!==wanted) continue
        dest ??= start
        const stripe=document.createElement('span')
        stripe.className='folio-rule'
        stripe.style.top=start/10+'%'
        stripe.style.height=(end-start)/10+'%'
        stripe.setAttribute('aria-hidden','true')
        markers.push(stripe)
      }
      if (Number.isFinite(offset?.y)) {
        const [,top]=view.convertToViewportPoint(0,offset.y)
        dest=1000*top/view.height
      }
      sheet.style.width=cssWidth+'px'
      sheet.style.height=Math.round(view.height)+'px'
      sheet.dataset.page=String(wanted)
      sheet.replaceChildren(canvas,text,...markers)
      sheet.style.visibility='visible'
      loading.hidden=true
      const after=sheet.getBoundingClientRect()
      const x=after.left-frame.left+viewport.scrollLeft
      const y=after.top-frame.top+viewport.scrollTop
      const restore=!keep && offset?.center
      viewport.scrollTo({
        left: x+after.width*(keep ? oldX : restore?.x ?? .5)-frame.width/2,
        top: keep || restore ? y+after.height*(keep ? oldY : restore.y)-frame.height/2 :
          (dest !== undefined ? Math.max(0,y+after.height*dest/1000-frame.height*.14) : 0),
        behavior:'instant',
      })
      const annotations=paperLinks(pdf,pageObject,view,dialog.dataset.file,follow)
        .then(group=>{ if (generation===serial) sheet.append(group) })
        .catch(()=>{}) // A missing annotation layer must leave the page readable.
      // Preserve selection and copy on the original typeset page.
      textLayer=new library.TextLayer({ textContentSource:pageObject.streamTextContent(), container:text, viewport:view })
      await Promise.all([textLayer.render(),annotations])
    } catch (reason) {
      if (serial!==generation) return
      // The rendered canvas remains useful if only text extraction failed.
      if (sheet.style.visibility==='hidden' || Number(sheet.dataset.page)!==wanted) {
        sheet.style.visibility='hidden'
        loading.hidden=true
        error.hidden=false
      }
    } finally {
      if (serial===generation) sheet.removeAttribute('aria-busy')
    }
  }

  function show(n,passage=null,push=true,position=null) {
    if (!Number.isInteger(n) || n<1 || n>total) return
    const entering=!dialog.open
    page=n
    active=passage
    offset=position
    if (entering) {
      trail.length=0
      scale=1
      controller=new AbortController()
      dialog.showModal()
      menu(!narrow.matches)
      select(passagesOrContents(passage,n))
      panel.scrollTop=0
      doc=load(controller.signal)
      doc.catch(()=>{}) // A hidden viewport may not paint until its menu closes.
      if (push) history.pushState({paperRoom:true},'',hash())
    } else {
      if (narrow.matches) menu(false)
      if (push) updateHash()
    }
    ui()
    paint()
  }
  function passagesOrContents(passage,n) {
    return passage || n===1 ? 'passages' : 'contents'
  }

  function navigate(anchor) {
    const ref=anchor.dataset.passage
    if (ref) show(notes.get(ref).spots[0][0],ref)
    else show(anchor===primary ? 1 : pageOf(anchor))
  }
  function normal(e) {
    return !e.defaultPrevented && !e.button && !e.altKey && !e.metaKey && !e.ctrlKey && !e.shiftKey
  }
  function follow(event,{page:target,at}) {
    if (!normal(event)) return
    event.preventDefault()
    const frame=viewport.getBoundingClientRect()
    const before=sheet.getBoundingClientRect()
    const center={
      x:(frame.left+frame.width/2-before.left)/before.width,
      y:(frame.top+frame.height/2-before.top)/before.height,
    }
    if (trail.length===24) trail.shift()
    trail.push({page,active,center})
    show(target,null,true,{y:at})
    viewport.focus({preventScroll:true})
  }
  back.onclick=()=>{
    const last=trail.pop()
    if (!last) return
    show(last.page,last.active,true,{center:last.center})
    viewport.focus({preventScroll:true})
  }
  for (const a of [primary,...links,...jump]) {
    a.setAttribute('aria-haspopup','dialog')
    a.addEventListener('click',event=>{
      if (!normal(event)) return
      event.preventDefault()
      returnTo=a
      navigate(a)
      if (jump.includes(a)) select('contents')
    })
  }
  list.addEventListener('click',event=>{
    const cross=event.target.closest('button[data-cross]')
    if (cross) {
      show(Number(cross.dataset.cross),active)
      if (narrow.matches) viewport.focus({preventScroll:true})
      return
    }
    const a=event.target.closest('a[data-passage], [data-mode="contents"] a')
    if (!a || !normal(event)) return
    event.preventDefault()
    navigate(a)
    if (narrow.matches) viewport.focus({preventScroll:true})
  })

  function move(delta) {
    const n=page+delta
    show(n,notes.get(active)?.spots.some(([p])=>p===n) ? active : null)
  }
  function zoom(amount) {
    scale=amount===0 ? 1 : Math.max(.65,Math.min(3,Number((scale*amount).toFixed(2))))
    ui(false)
    paint('keep')
  }
  button('previous').onclick=()=>move(-1)
  button('next').onclick=()=>move(1)
  button('out').onclick=()=>zoom(.8)
  button('fit').onclick=()=>zoom(0)
  button('in').onclick=()=>zoom(1.25)
  button('share').onclick=async()=>{
    try {
      await navigator.clipboard.writeText(location.href)
      notice.textContent='Link copied'
    } catch {
      const field=document.createElement('input')
      field.readOnly=true
      field.value=location.href
      field.setAttribute('aria-label','Copy this link')
      notice.replaceChildren(field)
      field.focus()
      field.select()
    }
    clearTimeout(copyTimer)
    copyTimer=setTimeout(()=>notice.replaceChildren(),4000)
  }
  for (const tab of tabs) tab.onclick=()=>select(tab.dataset.list)
  toc.onclick=()=>{
    menu(panel.hidden)
    if (narrow.matches && panel.hidden && !sheet.children.length) paint()
  }
  function commitPage() {
    const n=Number(field.value)
    if (Number.isInteger(n) && n>=1 && n<=total && n!==page) show(n)
    else field.value=page
  }
  field.addEventListener('focus',()=>field.select())
  field.addEventListener('change',commitPage)
  field.addEventListener('keydown',e=>{
    if (e.key!=='Enter') return
    e.preventDefault()
    commitPage()
    viewport.focus({preventScroll:true})
  })
  dialog.addEventListener('keydown',e=>{
    if (e.altKey || e.ctrlKey || e.metaKey || e.target.matches('input')) return
    if (narrow.matches && !panel.hidden) {
      if (e.key==='Escape') {
        e.preventDefault()
        menu(false)
        toc.focus()
        if (!sheet.children.length) paint()
      }
      return
    }
    const action={
      ArrowLeft:()=>move(-1),ArrowRight:()=>move(1),
      '+':()=>zoom(1.25),'=':()=>zoom(1.25),'-':()=>zoom(.8),'0':()=>zoom(0),
    }[e.key]
    if (typeof action==='function') { e.preventDefault(); action() }
  })

  narrow.addEventListener('change',()=>{ if (dialog.open) menu(!narrow.matches) })
  const observer=new ResizeObserver(()=>{
    clearTimeout(timer)
    if (!dialog.open || !viewport.clientWidth || width===viewport.clientWidth) return
    timer=setTimeout(()=>paint('keep'),90)
  })
  observer.observe(viewport)

  function onLocation() {
    const jump=/^#passage-([1-9]\d*)(?:-page-([1-9]\d*))?$/.exec(location.hash)
    const raw=/^#paper-page-([1-9]\d*)$/.exec(location.hash)
    if (jump && notes.has(jump[1])) {
      const { spots }=notes.get(jump[1])
      const target=Number(jump[2]) || spots[0][0]
      if (spots.some(([p])=>p===target)) show(target,jump[1],false)
      else if (dialog.open) dialog.close()
    }
    else if (raw && Number(raw[1])<=total) show(Number(raw[1]),null,false)
    else {
      if (dialog.open) dialog.close()
      if (returnTo) {
        // History navigation can reset focus after the dialog restores it.
        const trigger=returnTo
        returnTo=null
        requestAnimationFrame(()=>{ if (!dialog.open) trigger.focus({preventScroll:true}) })
      }
    }
  }
  dialog.addEventListener('close',()=>{
    if (dialog.open) return
    clearTimeout(timer)
    clearTimeout(copyTimer)
    cancel()
    controller?.abort()
    loadingTask?.destroy().catch(()=>{})
    loadingTask=doc=controller=null
    sheet.replaceChildren()
    sheet.removeAttribute('data-page')
    notice.replaceChildren()
    if (location.hash!==hash()) return
    if (history.state?.paperRoom) history.back()
    else {
      const anchor=notes.get(active)?.element ?? document.getElementById('passages')
      history.replaceState(history.state,'',active ? '#passages' : '#top')
      if (active) {
        anchor?.focus({preventScroll:true})
        anchor?.scrollIntoView({block:'center',behavior:'instant'})
      } else {
        primary.focus({preventScroll:true})
        scrollTo({top:0,behavior:'instant'})
      }
    }
  })
  window.addEventListener('hashchange',onLocation)
  onLocation()
}
