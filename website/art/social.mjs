// Static sharing artwork. The page itself never has to fetch its card.
import { createCanvas, GlobalFonts, loadImage, Path2D } from '@napi-rs/canvas'
import { createHash } from 'node:crypto'
import { join } from 'node:path'
import { path as gamePath } from '../visual/page.mjs'
import { date, slug } from '../lib/html.mjs'
import { fieldDrawing } from '../client/catalogue.mjs'
import { camera, intervals, point, pose } from '../compression/index.mjs'
import { makeRings, paint, project as ringProjection } from '../compression/storage/drawing.mjs'

const width = 1200, height = 630
const ink = '#191916', paper = '#f9f8f3', blue = '#1c4077'
const serif = 'PlateSerif,PlateExt,PlateGreek,PlateSymbols'
const sans = 'PlateSans', mono = 'PlateMono'
const hash = data => createHash('sha256').update(data).digest('hex')

function setType(ctx, family, size, spacing = 0, weight = 400) {
  ctx.font = `${weight} ${size}px ${family}`
  ctx.letterSpacing = spacing + 'px'
}

// A short last line is particularly distracting in a two-line title.
// Balance the lines at the largest size that fits the printed column.
export function headline(ctx, text) {
  const words = text.trim().split(/\s+/)
  for (let size = 78; size >= 32; size -= 2) {
    setType(ctx, serif, size, -.027 * size)
    const limit = Math.min(5, Math.floor(284 / size))
    const plans = [{ cost:0, lines:[] }]
    const column = 608
    for (let end = 1; end <= words.length; end++) {
      let best
      for (let i = end - 1; i >= 0; i--) {
        const s = words.slice(i,end).join(' ')
        const delta = column - ctx.measureText(s).width
        if (delta < 0) break
        const plan = plans[i]
        if (!plan || plan.lines.length >= limit) continue
        const cost = plan.cost + delta * delta + (/\b(the|and|in|a|an|of|to|for|on)$/i.test(s) ? 25000 : 0)
        if (!best || cost < best.cost) best = { cost, lines:[...plan.lines,s] }
      }
      plans.push(best)
    }
    if (plans.at(-1)) return { size, lines:plans.at(-1).lines }
  }
  throw Error('Cannot typeset social card for ' + text)
}

function labMark(ctx, x, y, scale) {
  ctx.save()
  ctx.translate(x,y)
  ctx.scale(scale,scale)
  ctx.lineWidth = 1.55
  for (let i=0; i<8; i++) {
    ctx.beginPath()
    ctx.ellipse(0,0,8.1,19,i*Math.PI/8,0,2*Math.PI)
    ctx.stroke()
  }
  ctx.restore()
}

function cover(ctx, print) {
  ctx.drawImage(print,0,-45,width,720)
  ctx.fillStyle = '#05092229'
  ctx.fillRect(0,0,width,height)
  ctx.textAlign = 'center'
  ctx.fillStyle = ctx.strokeStyle = '#fffdf8'
  labMark(ctx,600,158,1.58)
  setType(ctx,serif,85,7)
  ctx.fillText('CONJECTURE LAB',603,321)
  ctx.fillRect(534,378,132,1.3)
  setType(ctx,serif,36)
  ctx.fillText('Open mathematical research',600,467)
}

function proofMark(ctx, field, key) {
  const seed = parseInt(hash(key).slice(0,8),16)
  const yaw = ((seed % 73) - 36) * .009, pitch = (Math.floor(seed/73)%43 - 21)*.009
  const paths=fieldDrawing(field,yaw,pitch).map(d=>d ? new Path2D(d) : null)
  const bounds=paths.filter(Boolean).map(p=>p.getBounds())
  const low=i=>Math.min(...bounds.map(b=>b[i])), high=i=>Math.max(...bounds.map(b=>b[i]))
  const scale=Math.min(408/(high(2)-low(0)),325/(high(3)-low(1)))
  ctx.save()
  ctx.translate(924,322)
  ctx.scale(scale,scale)
  ctx.translate(-(low(0)+high(2))/2,-(low(1)+high(3))/2)
  ctx.lineCap='round'
  ctx.lineJoin='round'
  const palette=['#93a7c7','#526f9f',blue]
  for (const [i,p] of paths.entries()) {
    if (!p) continue
    ctx.strokeStyle=palette[i%3]
    ctx.lineWidth=i > 2 ? 18 : (field==='dynamical-systems' ? 3.2 : 4.3)
    ctx.stroke(p)
  }
  ctx.restore()
}

function notebookMark(ctx) {
  const project=camera(...pose)
  const xyz=[]
  for(const [band,{extra}] of intervals.entries()) {
    ctx.fillStyle=['#142853b8','#2e5696cd','#687dadcb','#224687ca','#ac6029c4'][band]
    ctx.beginPath()
    for(let i=0;i<extra;i++) {
      project(...point(band,i,extra),xyz)
      const x=924+374*(xyz[0]-.5), y=321+374*(xyz[1]-.5)
      ctx.moveTo(x+1.4,y)
      ctx.arc(x,y,1.2+.65*xyz[2],0,2*Math.PI)
    }
    ctx.fill()
  }
}

function article(ctx,page,sculptures) {
  const { entry, title, path }=page
  const isField=path.startsWith('/fields/')
  const notebook=path.startsWith('/notebooks/')
  const illustration=sculptures.get(entry?.id ?? path)
  ctx.fillStyle=paper
  ctx.fillRect(0,0,width,height)
  ctx.fillStyle=ctx.strokeStyle=ink
  labMark(ctx,86,74,1.25)
  setType(ctx,sans,32,-1,600)
  ctx.fillText('Conjecture Lab',122,85)
  setType(ctx,mono,18,.5)
  ctx.textAlign='right'
  ctx.fillText('conjectures.nist.al',1138,81)
  ctx.textAlign='left'
  ctx.fillStyle='#cecac0'
  for (const y of [125,519]) ctx.fillRect(62,y,1076,1)
  if (illustration) {
    const {img,x,y,size}=illustration
    ctx.drawImage(img,924-x*size/1280,322-y*size/1280,size,size)
  } else if (path==='/notebooks/two-copies/') {
    ctx.save()
    ctx.translate(706,104)
    paint(ctx,ringProjection(makeRings()),436)
    ctx.restore()
  } else if (notebook) {
    notebookMark(ctx)
  } else if (path==='/catalogue/') {
    ctx.strokeStyle=blue
    labMark(ctx,924,323,8.35)
  } else {
    proofMark(ctx,slug(entry?.area ?? (isField ? title : 'Algebra')),path)
  }
  const { lines, size }=headline(ctx,title)
  const first=337-(lines.length-1)*size*.515+size*.43
  ctx.fillStyle=ink
  lines.forEach((s,i)=>ctx.fillText(s,62,first+i*size*1.03))
  ctx.fillStyle=blue
  setType(ctx,mono,18,.65)
  const category=entry?.area ?? (path===gamePath ? 'Quantum information' : isField ? 'Catalogue' : notebook ? 'Research notebook' : 'Conjecture Lab')
  ctx.fillText(category.toUpperCase(),64,first-size-25)
  setType(ctx,sans,23,-.27)
  ctx.fillStyle='#423f38'
  ctx.fillText(page.reviewLabel ?? (notebook ? 'Hutter Prize experiment' : 'Open mathematical research'),63,582)
  if (entry?.date) {
    ctx.textAlign='right'
    ctx.fillText(date(entry.date),1137,582)
  }
}

export async function makeCards(dir) {
  const fonts={PlateSerif:'serif',PlateExt:'serif-extended',PlateGreek:'greek',PlateSymbols:'symbols',PlateMono:'mono',PlateSans:'sans'}
  for(const [family,file] of Object.entries(fonts)) {
    if(!GlobalFonts.registerFromPath(join(dir,'fonts',file+'.woff2'),family)) throw Error('Cannot load '+file)
  }
  const ctx=createCanvas(width,height).getContext('2d')
  const print=await loadImage(join(dir,'images/print-wide.webp'))
  const models=['/figures/','outcome-equality-bell-facet','amnesiac-flooding','klr-subunit-area-exact-leading']
  // Optical centres on each of the 1280-pixel model plates.
  const layout=[[678,668,423],[626,612,477],[633,642,471],[684,686,452]]
  const sculptures=new Map(await Promise.all(models.map(async (id,i)=>{
    const [x,y,size]=layout[i]
    return [id,{img:await loadImage(join(dir,'images/artwork-'+i+'.webp')),x,y,size}]
  })))
  sculptures.set(gamePath,{img:await loadImage(join(dir,'images/questions.webp')),x:640,y:640,size:444})
  return page=>{
    ctx.save()
    if(page.path==='/') cover(ctx,print)
    else article(ctx,page,sculptures)
    ctx.restore()
    const bytes=ctx.canvas.toBuffer('image/jpeg',89)
    const image=page.path==='/' ? '/images/social.jpg' : '/images/cards/'+hash(bytes).slice(0,20)+'.jpg'
    const alt=[page.title,page.entry?.area,page.reviewLabel,'Conjecture Lab'].filter(Boolean)
    return {image,bytes,imageAlt:[...new Set(alt)].join(' · ')}
  }
}
