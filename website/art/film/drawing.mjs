// An optical bench for a 1920 × 1080 master. Photography stays on its own
// focal plane. Moving points, geometry and type are drawn separately.
import { createCanvas, GlobalFonts, loadImage } from '@napi-rs/canvas'
import { existsSync } from 'node:fs'
import { plateName } from './plates.mjs'

export const W=1920, H=1080, cx=W/2, cy=H/2, tau=2*Math.PI
export const ink='#1d1c19', paper='#f4f1e8', white='#fffdf7', red='#b34420', blue='#193f76'
export const {sin,cos,hypot,sqrt,pow,exp,max,min,abs,PI}=Math
export const clamp=x=>max(0,min(1,x))
export const mix=(a,b,t)=>a+(b-a)*t
export const curve=x=>{const t=clamp(x);return t*t*(3-2*t)}
export const range=(x,a,b)=>curve((x-a)/(b-a))
export const ease=x=>1-(1-clamp(x))**3
export function seed(k) {
  return ()=>((k=Math.imul(1664525,k)+1013904223>>>0)/4294967296)
}

export async function makeDesk() {
  const fonts={serif:'LabRoman',italic:'LabItalic',sans:'LabSans',mono:'LabMono'}
  for(const [name,id] of Object.entries(fonts)){
    if(!GlobalFonts.registerFromPath('dist/fonts/'+name+'.woff2',id)) throw Error('Run npm run build to prepare the fonts.')
  }
  const images={}
  for(const k of ['chalk','thread','seminar','skywatch','observatory','mountain','bloom','prism','delta','sphere','limb','print-wide']) {
    const name=k+'.webp', source=existsSync('art/film/'+name)?'art/film/':'public/images/'
    images[k]=await loadImage(source+name)
  }
  const canvas=createCanvas(W,H), pen=canvas.getContext('2d')
  const grain=createCanvas(384,384), g=grain.getContext('2d'), pixels=g.createImageData(384,384)
  const random=seed(391)
  for(let i=0;i<pixels.data.length;i+=4) {
    const v=(random()+random())*126
    pixels.data[i]=pixels.data[i+1]=pixels.data[i+2]=v
    pixels.data[i+3]=255
  }
  g.putImageData(pixels,0,0)
  const grainPattern=pen.createPattern(grain,'repeat')
  const motes=Array.from({length:610},()=>[random(),random(),random(),random(),random()])
  const style={color:ink,font:'serif',size:102,tracking:-.034,align:'center',opacity:1,tilt:0}
  function sheet(color,alpha=1) {
    pen.save()
    pen.globalAlpha*=clamp(alpha)
    pen.fillStyle=color
    pen.fillRect(0,0,W,H)
    pen.restore()
  }
  function photo(key,density=0) {
    const src=images[key]
    const scale=max(W/src.width,H/src.height)
    // Static full-frame contact print. The limb has a wide negative, so
    // retain the sunrise in the right third of the 16:9 aperture.
    const dx=(W-scale*src.width)*(key==='limb'?.81:.5)
    pen.drawImage(src,dx,(H-scale*src.height)*.5,scale*src.width,scale*src.height)
    if(density) sheet('#030819',density)
  }
  async function insert(n){
    sheet(paper)
    const plate=await loadImage(plateName(n))
    pen.drawImage(plate,0,0,W,H)
  }
  function text(s,x=cx,y=cy,opts={}) {
    const {font,color,size,tracking,align,opacity,tilt}={...style,...opts}
    if (opacity<=0) return
    pen.save()
    pen.globalAlpha*=clamp(opacity)
    pen.fillStyle=color
    pen.font=size+'px '+fonts[font]
    pen.letterSpacing=(size*tracking)+'px'
    pen.textAlign=align
    pen.translate(x,y)
    pen.rotate(tilt)
    pen.fillText(s,0,size*(font==='serif'||font==='italic'?.284:.345))
    pen.restore()
  }
  function line(a,b,color=ink,width=2,alpha=1) {
    pen.save()
    pen.globalAlpha*=clamp(alpha)
    pen.beginPath()
    pen.moveTo(...a)
    pen.lineTo(...b)
    pen.strokeStyle=color
    pen.lineWidth=width
    pen.stroke()
    pen.restore()
  }
  function dot(x,y,r,color=ink,alpha=1) {
    if(r<=0||alpha<=0)return
    pen.save()
    pen.globalAlpha*=clamp(alpha)
    pen.fillStyle=color
    pen.beginPath()
    pen.arc(x,y,r,0,tau)
    pen.fill()
    pen.restore()
  }
  function arc(x,y,r,start=0,end=tau,color=ink,width=2,alpha=1) {
    if(r<=0||alpha<=0||start===end)return
    pen.save()
    pen.globalAlpha*=clamp(alpha)
    pen.strokeStyle=color
    pen.lineWidth=width
    pen.beginPath()
    pen.arc(x,y,r,start,end)
    pen.stroke()
    pen.restore()
  }
  function glow(x,y,r,color,alpha) {
    const fill=pen.createRadialGradient(x,y,0,x,y,r)
    fill.addColorStop(0,color)
    fill.addColorStop(.24,color+'80')
    fill.addColorStop(1,color+'00')
    pen.save()
    pen.globalAlpha*=clamp(alpha)
    pen.fillStyle=fill
    pen.fillRect(x-r,y-r,2*r,2*r)
    pen.restore()
  }
  function grainAt(n,level=.05) {
    pen.save()
    pen.translate(-((37*n)%379),-((57*n)%373))
    pen.globalCompositeOperation='overlay'
    pen.globalAlpha=level
    pen.fillStyle=grainPattern
    pen.fillRect(0,0,W+385,H+385)
    pen.restore()
  }
  function dust(t,origin=[120,290],gain=1) {
    pen.save()
    pen.fillStyle='#ffddb0'
    for (const [a,b,z,h,j] of motes) {
      const px=W*a+(3+27*z)*sin(t*(.4+h)+a*48)
      const py=(H*b+(h-.48)*44*t+sin(t*.72+j*4)*12+H)%H
      const light=exp(-(((px-origin[0])**2+(py-origin[1])**2)*.0000028))
      const weight=.78+.22*sin(t*4.3+1.6*a)
      pen.globalAlpha=clamp(gain*light*(.15+.62*h)*weight)
      pen.beginPath()
      pen.arc(px,py,.46+2.35*z**5,0,tau)
      pen.fill()
    }
    pen.restore()
  }
  function rosette(x,y,r,f,angle=0,color=ink) {
    pen.save()
    pen.translate(x,y)
    pen.rotate(angle)
    pen.strokeStyle=color
    pen.lineWidth=max(1.7,r*.071)
    for(let i=0;i<8;i++) {
      const progress=ease((f-i*.044)*1.53)
      if(!progress)continue
      pen.beginPath()
      pen.ellipse(0,0,r*.4263,r,i*PI/8,-PI/2,-PI/2+tau*progress)
      pen.stroke()
    }
    pen.restore()
  }
  function caption(s,x,y,options={}) {
    text(s,x,y,{font:'mono',size:26,tracking:.065,...options})
  }
  return {canvas,pen,sheet,photo,insert,text,caption,line,dot,arc,glow,grainAt,dust,rosette,motes}
}
