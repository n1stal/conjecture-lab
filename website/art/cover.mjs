import { createPrint } from './etching.mjs'
import { createSound } from './sound.mjs'

const clamp = (x,lo=0,hi=1) => Math.min(hi,Math.max(lo,x))
const approach = (a,b,factor) => a+(b-a)*factor

// The title is never gated on WebGL or audio. These two enhancements share
// one clock so leaving the page or starting the film suspends both.
export function mountCover() {
  const section = document.querySelector('.cover')
  const field = section.querySelector('.cover-print')
  const copy = section.querySelector('.frontispiece')
  const canvas = field.querySelector('canvas')
  const listen = document.querySelector('.listen')
  const sound = createSound()
  let gl, print, fence, disposed = false, started = false, ready = false
  let paused = true, covered = false, visible = true, frame = 0, last = 0, elapsed = 0
  let px = 0, py = 0, mx = 0, my = 0, scene = 0, soundOn = false
  let height, width, target = 0, journey = 0, energy = 0
  let resized = true, scroll = true, budget = 1_250_000, cost = 0, submitted = 0, sampled = 0
  let bufferWidth = 0, bufferHeight = 0
  const queue = () => {
    if (!frame && !disposed && !covered && !document.hidden) frame=requestAnimationFrame(tick)
  }
  function resize() {
    width=section.clientWidth
    height=section.clientHeight
    const ratio = Math.min(1.65,devicePixelRatio,Math.sqrt(budget/Math.max(1,width*height)))
    bufferWidth=Math.max(1,Math.round(width*ratio))
    bufferHeight=Math.max(1,Math.round(height*ratio))
    // Resizing a WebGL surface clears it. Fit the static print until a
    // complete new frame can be drawn, including while motion is paused.
    if (ready && (canvas.width!==bufferWidth || canvas.height!==bufferHeight) && (!visible || paused)) {
      ready=false
      field.classList.remove('printing')
    }
    resized=false
    scroll=true
  }
  function prepare() {
    try {
      gl=canvas.getContext('webgl2',{alpha:false,antialias:false,depth:false,powerPreference:'low-power'})
      if (!gl) return
      print=createPrint(gl)
      last=0
      resized=true
      queue()
    } catch { release() }
  }
  function release() {
    field.classList.remove('printing')
    if (fence) gl.deleteSync(fence)
    fence=null
    print?.dispose()
    print=null
    ready=false
  }
  function requestPrint() {
    if (disposed || paused || started || !visible) return
    started=true
    const begin = () => {
      if (!disposed && !paused && visible) prepare()
      else started=false
    }
    if ('requestIdleCallback' in window) requestIdleCallback(begin,{timeout:850})
    else setTimeout(begin,70)
  }
  function sample(now) {
    // Limit the queue to one frame. A tablet or software renderer should
    // always have headroom to scroll, search, or open a paper.
    if (!fence) return true
    if (gl.clientWaitSync(fence,0,0)===gl.TIMEOUT_EXPIRED) return false
    gl.deleteSync(fence)
    fence=null
    if (now-submitted<600 && !document.hidden) {
      cost+=now-submitted
      if (++sampled===6) {
        const rate=cost/sampled
        let next=budget
        if (rate>36) next=Math.max(380_000,Math.floor(budget*.68))
        if (rate<19) next=Math.min(1_250_000,Math.ceil(budget*1.14))
        if (next!==budget) resized=true
        budget=next
        cost=sampled=0
      }
    }
    return true
  }
  function audio() {
    sound.update({time:elapsed,journey,energy,pan:px,burst:0,scene})
  }
  function tick(now) {
    frame=0
    if (covered || disposed || document.hidden) { last=0; return }
    if (resized) resize()
    if (scroll) {
      scroll=false
      target=clamp(-section.getBoundingClientRect().top/Math.max(1,height))
      if (visible) {
        const y=paused ? 0 : target
        field.style.translate='0 '+(y*height*.48).toFixed(2)+'px'
        copy.style.setProperty('--lift',(y*height*.11).toFixed(2)+'px')
        copy.style.setProperty('--opacity',String(1-clamp((y-.14)/.46)))
      }
    }
    const dt=last ? clamp((now-last)*.001,.001,.12) : 1/60
    const step=1-Math.exp(-dt*12.5)
    last=now
    elapsed+=dt
    px=approach(px,mx,1-Math.exp(-dt*4.3))
    py=approach(py,my,1-Math.exp(-dt*4.3))
    const travel=target-journey
    journey=approach(journey,target,step)
    energy=approach(energy,clamp(Math.abs(travel)*4.5),step)
    if (soundOn) audio()
    if (!visible || paused || !print) {
      if (soundOn && (Math.abs(travel)>.002 || energy>.002)) queue()
      else last=0
      return
    }
    if (sample(now) && (now-submitted>=38 || !ready || energy>.06 || canvas.width!==bufferWidth || canvas.height!==bufferHeight)) {
      if (canvas.width!==bufferWidth) canvas.width=bufferWidth
      if (canvas.height!==bufferHeight) canvas.height=bufferHeight
      try { print.draw({time:elapsed,journey,pointerX:px,pointerY:py}) }
      catch { release();return }
      fence=gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE,0)
      submitted=now
      if (!ready) {
        ready=true
        field.classList.add('printing')
      }
    }
    queue()
  }
  function freeze(value) {
    paused=value
    document.body.classList.toggle('motion-stopped',value)
    if (!paused) requestPrint()
    else resized=true
    scroll=true
    queue()
  }
  function select(index) {
    if (index===scene) return
    scene=index
    audio()
    if (scene) sound.ping('discover',0)
  }
  canvas.addEventListener('webglcontextlost',event=>{
    event.preventDefault()
    release()
  })
  canvas.addEventListener('webglcontextrestored',()=>{
    started=false
    requestPrint()
  })
  listen.hidden=!(window.AudioContext||window.webkitAudioContext)
  listen.addEventListener('click',async ()=>{
    if(listen.disabled) return
    if (soundOn) { sound.disable(); soundOn=false }
    else {
      listen.disabled=true
      audio()
      soundOn=await sound.enable()
      listen.disabled=false
      if (!soundOn) {
        const feedback=document.querySelector('.feedback')
        feedback.textContent='Audio is unavailable in this browser.'
        setTimeout(()=>{if(feedback.textContent.startsWith('Audio is'))feedback.textContent=''},3700)
      }
    }
    const label=soundOn ? 'Sound on' : 'Sound off'
    listen.setAttribute('aria-pressed',String(soundOn))
    listen.setAttribute('aria-label',label)
    listen.querySelector('.sound-caption').textContent=label
    queue()
  })
  function suspend() {
    covered=!!document.querySelector('dialog[open]')
    sound.suspend(covered || document.hidden)
    last=0
    queue()
  }
  for(const d of document.querySelectorAll('dialog')) new MutationObserver(suspend).observe(d,{attributes:true,attributeFilter:['open']})
  new IntersectionObserver(([item])=>{
    visible=item.isIntersecting
    scroll=true
    if(visible) requestPrint()
    queue()
  }).observe(section)
  new ResizeObserver(()=>{ resized=true;queue() }).observe(section)
  section.addEventListener('pointermove',e=>{
    if (e.pointerType==='touch'||paused) return
    mx=clamp(e.clientX/width*2-1,-1,1)
    my=clamp(e.clientY/height*2-1,-1,1)
    queue()
  },{passive:true})
  section.addEventListener('pointerleave',()=>{mx=my=0})
  addEventListener('scroll',()=>{ if (visible) { scroll=true;queue() } },{passive:true})
  document.addEventListener('visibilitychange',suspend)
  addEventListener('pageshow',suspend)
  addEventListener('pagehide',e=>{
    sound.suspend(true)
    if (!e.persisted) {
      disposed=true
      sound.dispose()
      release()
    }
  })
  return {freeze,select}
}
