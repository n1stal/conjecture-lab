// Production stills from the actual scenes, rendered offline with SwiftShader.
import { chromium } from '@playwright/test'
import { build } from 'esbuild'
import { mkdir } from 'node:fs/promises'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
import sharp from 'sharp'
import { inspectionFrame, printPath } from './sections.mjs'
import { observations } from '../lib/observations.mjs'

export async function makeCamera(entry='art/etching.mjs') {
  const bundle = await build({entryPoints:[entry],bundle:true,format:'iife',globalName:'Artwork',write:false})
  const browser = await chromium.launch({args:['--enable-unsafe-swiftshader','--use-angle=swiftshader']})
  try {
    const page=await browser.newPage()
    page.on('pageerror',console.error)
    page.on('console',message=>{if(message.type()==='error') console.error(message.text())})
    await page.addScriptTag({content:bundle.outputFiles[0].text})
    await page.evaluate(async ()=>{
      const c=document.createElement('canvas')
      const gl=c.getContext('webgl2',{alpha:!Artwork.createPrint,antialias:true,depth:true,preserveDrawingBuffer:true})
      if(!gl) throw Error('A WebGL2 renderer is required for the stills')
      const world=Artwork.createPrint ? Artwork.createPrint(gl) : Artwork.createArtwork(c)
      window.take=opts=>{
        if(c.width!==opts.w || c.height!==opts.h) {c.width=opts.w;c.height=opts.h}
        const params={time:0,journey:0,pointerX:0,pointerY:0,...opts}
        if (world.draw) world.draw(params)
        else world.render(params)
        const err=gl.getError()
        if(err)throw Error('WebGL error '+err)
        return c.toDataURL(opts.lossy?'image/jpeg':'image/png',.96).split(',')[1]
      }
    })
    const capture=async (w,h,options={})=>Buffer.from(await page.evaluate(data=>window.take(data),{w,h,...options}),'base64')
    return {capture,close:()=>browser.close()}
  } catch(e) { await browser.close(); throw e }
}

if (path.resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  const models=process.argv[3]==='models' || process.argv[3]==='studies'
  const camera = await makeCamera(process.env.ART_ENTRY || (models ? 'art/artwork.mjs' : 'art/etching.mjs'))
  try {
    const dir=process.argv[2]||'public/images'
    await mkdir(dir,{recursive:true})
    if(process.argv[3]==='frames'){
      const frames=JSON.parse(process.argv[4])
      for(const [i,frame] of frames.entries()) {
        const {width=1120,height=700,...opts}=frame
        const src=await camera.capture(width,height,opts)
        await sharp(src).png().toFile(path.join(dir,i+'.png'))
      }
    } else if(process.argv[3]==='studies') {
      for (const [shape, exercise] of observations.entries()) {
        for(let i=1;i<exercise.choices.length;i++) {
          const src=await camera.capture(1600,1600,inspectionFrame(shape,i,exercise.miss))
          const file=path.basename(printPath(shape,i))
          await sharp(src).resize(1050).webp({quality:89,effort:6}).toFile(path.join(dir,file))
        }
      }
    } else if (models) {
      for(let i=0;i<4;i++) {
        const src=await camera.capture(1920,1920,{progress:i/3,scale:.82})
        await sharp(src).resize(1280).webp({quality:90,effort:6}).toFile(path.join(dir,'artwork-'+i+'.webp'))
      }
    } else {
      for(const [name,w,h,q] of [['wide',1920,1152,88],['tall',968,1792,85],['square',1440,1360,86]]) {
        const src=await camera.capture(w,h)
        await sharp(src).webp({quality:q,effort:6}).toFile(path.join(dir,'print-'+name+'.webp'))
      }
    }
  } finally { await camera.close() }
}
