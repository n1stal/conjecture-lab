// Read only link annotations on this page. Other PDF actions and embedded
// content have no role in the reader. Positions below follow the viewport,
// so they stay aligned even when the canvas uses a different pixel density.
function description(name) {
  const match=/^([a-z]+)\*?\.([\w.-]+)$/i.exec(name)
  if (!match) return 'Reference'
  const [,kind,number]=match
  if (kind==='cite') return 'Citation'
  const type={section:'Section',appendix:'Appendix',equation:'Equation',figure:'Figure',
    table:'Table',footnote:'Footnote',page:'Page'}[kind]
  return type && /^\d+([.]\d+)*$/.test(number) ? type+' '+number : 'Reference'
}

async function resolve(link,pdf,path) {
  if (link.url) {
    if (!/^https?:\/\//i.test(link.url)) return
    const to=new URL(link.url)
    if (to.username || to.password) return
    return {href:to.href,label:'Open '+to.hostname+' in a new tab'}
  }
  if (!link.dest) return
  const destination=Array.isArray(link.dest) ? link.dest : await pdf.getDestination(link.dest)
  if (!destination) return
  const [ref,type,,y]=destination
  const page=1+(Number.isInteger(ref) ? ref : await pdf.getPageIndex(ref))
  if (!Number.isInteger(page) || page<1 || page>pdf.numPages) return
  const at=type?.name==='XYZ' && Number.isFinite(y) ? y : null
  return { href:path+'#page='+page, label:description(link.dest)+' on page '+page, page, at }
}

export async function paperLinks(pdf,page,view,path,follow) {
  const found=await page.getAnnotations({intent:'display'})
  const group=document.createElement('div')
  group.className='folio-references'
  const links=await Promise.all(found.filter(a=>a.subtype==='Link' && a.rect?.length===4).map(async item=>{
    // A broken citation must not suppress the remaining links.
    const dest=await resolve(item,pdf,path).catch(()=>null)
    if (!dest) return
    const [x0,y0,x1,y1]=item.rect
    const [x,y]=view.convertToViewportPoint(x0,y0)
    const [xx,yy]=view.convertToViewportPoint(x1,y1)
    if (![x,y,xx,yy].every(Number.isFinite) || xx===x || yy===y) return
    const anchor=document.createElement('a')
    anchor.href=dest.href
    anchor.setAttribute('aria-label',dest.label)
    anchor.title=dest.label
    if (dest.page) anchor.addEventListener('click',event=>follow(event,dest))
    else {
      anchor.target='_blank'
      anchor.rel='noopener noreferrer'
    }
    const hp=n=>100*n/view.width+'%', vp=n=>100*n/view.height+'%'
    Object.assign(anchor.style,{
      left:hp(Math.min(x,xx)),top:vp(Math.min(y,yy)),
      width:hp(Math.abs(x-xx)),height:vp(Math.abs(y-yy)),
    })
    return anchor
  }))
  group.append(...links.filter(Boolean))
  return group
}
