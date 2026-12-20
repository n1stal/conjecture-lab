// Camera inserts. Render once, so changing a caption does not require
// another WebGL pass. The files are never served to visitors.
import { makeCamera } from '../render.mjs'
import { mkdir, writeFile } from 'node:fs/promises'
import path from 'node:path'
import { existsSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

export const cache=process.env.FILM_CACHE || 'art/film/.cache'
export const plateName=n=>path.join(cache,'plate-'+n+'.png')

export function instrument(n) {
  if(n>=172 && n<212) {
    // Match the observatory aperture to the opening in the trefoil.
    const u=(n-172)/40
    return {progress:0,time:u*2.7,spinX:.01+.13*u,spinY:-.31+.59*u,scale:1.04+.63*u*u}
  }
  if(n>=720 && n<744) {
    // All four sections of the ten roots on the plate in the paper.
    const u=(n-720)/24
    return {progress:1,spinX:.44-.71*u,spinY:.18-.23*u,time:u*2,scale:.91+.75*u*u}
  }
  if(n>=763 && n<779) {
    const u=(n-763)/16
    return {progress:1/3,time:2+u*.48,spinX:.19,spinY:-.39+.65*u,scale:1.51+.16*u}
  }
  return null
}

async function render() {
  await mkdir(cache,{recursive:true})
  const camera = await makeCamera('art/artwork.mjs')
  try {
    for(let n=0;n<1080;n++) {
      const pose=instrument(n)
      if(!pose || existsSync(plateName(n))) continue
      await writeFile(plateName(n),await camera.capture(1920,1080,pose))
    }
  } finally { await camera.close() }
}
if(path.resolve(process.argv[1])===fileURLToPath(import.meta.url)) await render()
