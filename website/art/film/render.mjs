// From website/, run npm run build, generate the score and camera plates,
// then run node art/film/render.mjs [output.mp4]. Use --frames 3,60,... for proofs.
import { makeDesk } from './drawing.mjs'
import { cache } from './plates.mjs'
import { expose } from './cut.mjs'
import { spawn } from 'node:child_process'
import { mkdir, rename, writeFile } from 'node:fs/promises'
import path from 'node:path'
import { once } from 'node:events'

const desk=await makeDesk()
await mkdir(cache,{recursive:true})
if (process.argv[2]==='--frames') {
  const frames=(process.argv[3] || Array.from({length:36},(_,i)=>i*30+14).join(',')).split(',').map(Number)
  for(const n of frames) {
    const canvas=await expose(desk,n)
    await writeFile(path.join(cache,'frame-'+n+'.png'),await canvas.encode('png'))
  }
} else {
  const out=process.argv[2]||'public/film.mp4'
  const tmp=out+'.work.mp4'
  const ff=spawn('ffmpeg',[
    '-hide_banner','-loglevel','error','-y','-f','rawvideo','-pix_fmt','rgba','-s','1920x1080','-framerate','30','-i','pipe:0',
    '-i','art/audio/score.wav','-vf','scale=out_color_matrix=bt709:out_range=tv,format=yuv420p',
    '-c:v','libx264','-preset','medium','-crf',process.env.FILM_CRF||'21','-threads','4',
    '-color_primaries','bt709','-color_trc','bt709','-colorspace','bt709','-g','60',
    '-c:a','aac','-b:a','192k','-ar','48000','-movflags','+faststart',
    '-metadata','title=Where does a proof begin?','-metadata','artist=Conjecture Lab','-t','36',tmp
  ],{stdio:['pipe','inherit','inherit']})
  const done=once(ff,'close')
  try {
    for(let n=0;n<1080;n++){
      const canvas=await expose(desk,n)
      if (!ff.stdin.write(canvas.data())) await once(ff.stdin,'drain')
      if (n%120===119) console.log(Math.round((n+1)/30)+' s')
    }
    ff.stdin.end()
    const [exit]=await done
    if(exit!==0) throw Error('Encoding failed')
    await rename(tmp,out)
  } finally { if(ff.exitCode===null)ff.kill() }
}
