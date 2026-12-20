import { createArtwork } from '../art/artwork.mjs'
import { inspectionFrame, printPath } from '../art/sections.mjs'
import { mountCover } from '../art/cover.mjs'

const $ = selector => document.querySelector(selector)
const exhibit = $('.exhibition')
const stage = $('.stage')
const light = $('.studio-light')
const canvas = $('.sculpture')
const chapters = Array.from(document.querySelectorAll('.chapter'))
const controls = Array.from(document.querySelectorAll('.chapter-nav a'))
const changeMotion = $('.motion-control')
const scrollHint = $('.scroll-hint')
const reduce = matchMedia('(prefers-reduced-motion: reduce)')
const film = $('.film')
const inspector = $('.inspector')
const view = $('.inspect-target')
const models = Array.from(inspector.querySelectorAll('.model-text'))
const cover = mountCover()
const clamp = (x, min = 0, max = 1) => Math.min(max, Math.max(min, x))
const mix = (x, y, t) => x + (y - x) * t
function smooth(x) { x = clamp(x); return x * x * (3 - 2 * x) }

let art, placed = false, inView = false, frozen = reduce.matches || !!navigator.connection?.saveData
let frame = 0, previous = 0, elapsed = 0, needsCamera = true, needsSize = true
let shots = [], width, height, active = -1, inline = false, fits = true
let pointerX = 0, pointerY = 0, targetX = 0, targetY = 0
let camera = {}
let model = 0, spinX = 0, spinY = 0, zoom = 1
let choice = 0, shape = 0, pulseStart = null
const miss = Number($('.inspector-meta').dataset.miss)
const pointers = new Map()
let drag, backup

function invalidate(size = false) {
  if (size) needsSize = true
  needsCamera = true
  if (!frame && !document.hidden) frame = requestAnimationFrame(paint)
}

function measure() {
  needsSize = false
  width = stage.clientWidth
  height = stage.clientHeight
  const w = canvas.clientWidth, h = canvas.clientHeight
  if (w && h && art) {
    const dpr = Math.min(devicePixelRatio, 2, Math.sqrt(1700000 / (w*h)))
    const bufferW = Math.round(w*dpr), bufferH = Math.round(h*dpr)
    if (canvas.width !== bufferW) canvas.width = bufferW
    if (canvas.height !== bufferH) canvas.height = bufferH
  }
  inline = getComputedStyle(chapters[0].firstElementChild).display === 'flex'
  shots = chapters.map((chapter, i) => {
    const { top, height:h } = chapter.getBoundingClientRect()
    const slot = chapter.querySelector('.chapter-art').getBoundingClientRect()
    const diameter = inline ? Math.min(slot.width * 1.245, slot.height * 1.08) :
      Math.min(slot.width * 1.08,height * .93)
    return {
      top:top + scrollY, height:h, shape:Number(chapter.dataset.shape),
      x:(slot.left + slot.width * (inline || i%2===0 ? .50 : .45)) / width,
      y:(slot.top - top + slot.height * .5) / height,
      scale:.82 * diameter / Math.min(width,height),
    }
  })
  // Keep the entire story reachable at high zoom or in short windows.
  fits = shots.every(shot => shot.height <= height+2)
  if (!fits) {
    placed = false
    exhibit.classList.remove('live-art')
  }
}

function updateStage() {
  needsCamera = false
  const y = window.scrollY
  const last = shots.length - 1
  const i = clamp(shots.findLastIndex(s => s.top <= y),0,last - 1)
  const a = shots[i], b = shots[i+1]
  const u = clamp((y-a.top) / (b.top-a.top))
  const next = i + Number(u >= .5)
  if (active !== next) {
    active = next
    controls.forEach((link,n) => n === active ? link.setAttribute('aria-current','step') : link.removeAttribute('aria-current'))
    scrollHint.href = controls[active + 1]?.hash ?? '#fields'
    scrollHint.lastElementChild.textContent = active === last ? 'Research index' : 'Next result'
  }
  $('.masthead').classList.toggle('solid',y > shots[0].top - .14*height)
  exhibit.classList.toggle('in-frame',y > shots[0].top - height*.26)
  cover.select(y > shots[0].top-height*.5 ? shots[active].shape : 0)
  // The object crosses through the space between the outgoing and incoming
  // columns. A phone has one column, so the camera stays alongside the art.
  const pan = smooth((u-.19)/.62)
  const middle = Math.sin(pan*Math.PI)
  let x = mix(a.x,b.x,pan), cy = mix(a.y,b.y,pan)
  let scale = mix(a.scale,b.scale,pan)
  if (inline) {
    // Keep a single continuous object on the narrow screen, too. The
    // sculpture rises into the empty area between the two captions.
    cy = mix(cy, .50, middle)
    scale = mix(scale, .84, middle)
  } else {
    scale *= 1 + .08*middle
    cy -= .02*middle
  }
  light.style.left = (x*100).toFixed(2)+'%'
  light.style.top = (cy*100).toFixed(2)+'%'
  camera = { centerX:x, centerY:cy, scale, progress:mix(a.shape,b.shape,u)/3 }
  const motion = !frozen && art && fits
  for (const [j,shot] of shots.entries()) {
    const d = (shot.top - Math.min(y,shots[last].top))/height
    const copy = chapters[j].querySelector('.chapter-copy')
    const blend = motion ? smooth((Math.abs(d)-.09)/.29) : 0
    copy.style.setProperty('--fade', String(1-blend))
    copy.classList.toggle('away',blend > .97)
    copy.style.setProperty('--rise', String(motion ? -height*clamp(d,-.4,.4)*(inline ? .83 : .68) : 0)+'px')
  }
}

function paint(now) {
  frame = 0
  if (needsSize) measure()
  if (needsCamera) updateStage()
  const inspecting = inspector.open
  const playing = !document.hidden && !film?.open && !$('.search-panel').open && ((inView && scrollY>shots[0].top-height*.93) || inspecting)
  const dt = previous ? clamp((now - previous) / 1000,0,.065) : 0
  previous = playing && !frozen ? now : 0
  if (art && playing && (inspecting || (!frozen && fits))) {
    if (!inspecting && !art.free()) { frame = requestAnimationFrame(paint); return }
    if (!inspecting) elapsed += dt
    const alpha = 1-Math.exp(-5.4*dt)
    pointerX = mix(pointerX,targetX,alpha)
    pointerY = mix(pointerY,targetY,alpha)
    // On a manual round change each message travels once and stops on its
    // own link. Reduced motion goes straight to the same annotated frame.
    const pulse = pulseStart === null || frozen ? 1 : clamp((now - pulseStart)/680)
    const settings = inspecting ?
      { ...inspectionFrame(shape,choice,miss,.11+.55*pulse), spinX, spinY, scale:.94 * zoom } :
      { ...camera, time:elapsed, pointerX, pointerY }
    art.render(settings)
    if (!placed && !inspecting) {
      exhibit.classList.add('live-art')
      placed = true
    }
    if (!inspecting || pulse<1) frame = requestAnimationFrame(paint)
  }
}

function updateMotion() {
  if (frozen || !art) {
    exhibit.classList.remove('live-art')
    placed = false
  }
  cover.freeze(frozen)
  changeMotion.classList.toggle('paused',frozen)
  changeMotion.setAttribute('aria-label', frozen ? 'Play motion' : 'Pause motion')
  invalidate(true)
}
function initialize() {
  // A full-resolution still is present until a real frame has been rendered.
  try { art = createArtwork(canvas) }
  catch { art = null }
  updateMotion()
}
canvas.addEventListener('webglcontextlost',event => {
  event.preventDefault()
  art = null
  updateMotion()
  if (inspector.open) showModel(model)
})
canvas.addEventListener('webglcontextrestored',()=>{
  initialize()
  if (inspector.open) showModel(model)
})
changeMotion.addEventListener('click',()=>{ frozen = !frozen; updateMotion() })
reduce.addEventListener('change',()=>{ frozen = reduce.matches; updateMotion() })

// The viewer reuses the same scene and GPU resources in an accessible modal.
function resetView() {
  zoom = 1
  spinX = spinY = 0
  if (backup) backup.style.transform = ''
  invalidate(true)
}
function showModel(index) {
  model = (index + models.length) % models.length
  shape = Number(models[model].dataset.shape)
  inspector.querySelector('[data-number]').textContent = String(model+1).padStart(2,'0')
  models.forEach((el,i) => { el.hidden = i !== model })
  inspector.querySelector('[data-title]').textContent = models[model].querySelector('h2').textContent
  $('.inspector-tools').hidden = !art
  view.tabIndex = art ? 0 : -1
  if (art) view.setAttribute('aria-describedby','inspect-instructions')
  else view.removeAttribute('aria-describedby')
  backup?.remove()
  backup = null
  if (art) view.append(canvas)
  else {
    backup = new Image()
    backup.alt = ''
    view.append(backup)
  }
  readSelection()
  resetView()
}

function readSelection(user = false) {
  const panel=models[model]
  choice=Number(panel.querySelector('input:checked').value)
  for (const el of panel.querySelectorAll('[data-reading]')) {
    el.hidden=Number(el.dataset.reading)!==choice
  }
  pulseStart=user && shape===2 && choice>0 && choice<=3 && !frozen ? performance.now() : null
  if (backup) backup.src=printPath(shape,choice)
  invalidate(true)
}
inspector.addEventListener('change',e=>{
  if(e.target.matches('.model-choices input')) readSelection(true)
})

function openModel(index) {
  // Begin a new visit with the complete model. Within the viewer preserve
  // each selection while comparing neighboring exhibits.
  for (const panel of models) panel.querySelector('input').checked=true
  inspector.showModal()
  showModel(index)
}
$('.inspect-model').addEventListener('click',()=>openModel(Math.max(0,active)))
chapters.forEach((section,i)=>section.querySelector('.study-open').addEventListener('click',()=>openModel(i)))
inspector.addEventListener('close',()=>{
  stage.append(canvas)
  backup?.remove()
  drag = backup = null
  pointers.clear()
  pulseStart = null
  invalidate(true)
})
function changeZoom(factor) {
  zoom = clamp(zoom*factor,.48,2.4)
  invalidate()
}
inspector.querySelectorAll('[data-zoom]').forEach(button => button.addEventListener('click',()=>changeZoom(1.16**Number(button.dataset.zoom))))
inspector.querySelectorAll('[data-model]').forEach(button => button.addEventListener('click',()=>showModel(model+Number(button.dataset.model))))
inspector.querySelector('[data-reset]').addEventListener('click',resetView)
// Start a new drag at the current orientation whenever a finger enters
// or leaves the gesture. A two-finger pinch scales around the center.
function startDrag() {
  if (!pointers.size) { drag=null; return }
  const [a,b]=pointers.values()
  drag={x:a.x,y:a.y,spinX,spinY,zoom,span:b ? Math.hypot(a.x-b.x,a.y-b.y) : 0}
}
view.addEventListener('pointerdown',e=>{
  if (!art || e.button !== 0 || pointers.size===2) return
  view.setPointerCapture(e.pointerId)
  pointers.set(e.pointerId,{x:e.clientX,y:e.clientY})
  startDrag()
})
view.addEventListener('pointermove', e => {
  if (!drag || !pointers.has(e.pointerId)) return
  pointers.set(e.pointerId,{x:e.clientX,y:e.clientY})
  if (pointers.size===2) {
    const [a,b]=pointers.values()
    if (drag.span<5) { startDrag(); return }
    zoom=clamp(drag.zoom*Math.hypot(a.x-b.x,a.y-b.y)/drag.span,.48,2.4)
    invalidate()
    return
  }
  const units = Math.PI / Math.max(100,Math.min(view.clientWidth,view.clientHeight))
  spinY = drag.spinY+(e.clientX-drag.x)*units
  spinX = drag.spinX+(e.clientY-drag.y)*units
  invalidate()
})
view.addEventListener('lostpointercapture',e=>{
  if(pointers.delete(e.pointerId)) startDrag()
})
view.addEventListener('wheel',e=>{
  if (!art || e.ctrlKey || e.metaKey || inspector.scrollHeight > inspector.clientHeight) return
  e.preventDefault()
  changeZoom(Math.exp(-clamp(e.deltaY,-150,150)*.0018))
},{passive:false})
inspector.addEventListener('keydown',e=>{
  if (e.altKey || e.ctrlKey || e.metaKey || e.target.matches('input[type="radio"]')) return
  if (e.key === 'ArrowLeft') art ? spinY -= .15 : showModel(model-1)
  else if (e.key === 'ArrowRight') art ? spinY += .15 : showModel(model+1)
  else if (e.key === 'ArrowDown') spinX += .15
  else if (e.key === 'ArrowUp') spinX -= .15
  else if (e.key === 'Home') resetView()
  else if (e.key === '+' || e.key === '=') changeZoom(1.16)
  else if (e.key === '-') changeZoom(1/1.16)
  else return
  e.preventDefault()
  invalidate()
})

if (film) {
  const video = film.querySelector('video')
  $('.play-film').addEventListener('click', event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || !film.showModal) return
    event.preventDefault()
    film.showModal()
    // Some mobile browsers probe <source> even with preload="none".
    // Keep the entire cover independent of all film requests.
    if (!video.querySelector('source[src]')) {
      video.poster = video.dataset.poster
      for (const source of video.querySelectorAll('[data-src]')) source.src = source.dataset.src
      video.load()
    }
    if (video.ended) video.currentTime = 0
    video.play().catch(()=>video.focus())
    invalidate()
  })
  film.addEventListener('close',()=>{ video.pause(); invalidate() })
}
$('.search-panel').addEventListener('close',()=>invalidate())
const layout = new ResizeObserver(()=>invalidate(true))
for (const el of [stage,view,...chapters,...document.querySelectorAll('.chapter-art')]) layout.observe(el)
new IntersectionObserver(([entry])=>{
  inView = entry.isIntersecting
  invalidate()
}).observe(exhibit)
addEventListener('scroll',()=>invalidate(),{passive:true})
addEventListener('resize',()=>invalidate(true))
addEventListener('pageshow',()=>invalidate(true))
document.addEventListener('visibilitychange',()=>invalidate(true))
document.addEventListener('pointermove',e=>{
  if (frozen || e.pointerType === 'touch' || inspector.open || !inView) return
  targetX = clamp(2*e.clientX/width-1,-1,1)
  targetY = clamp(2*e.clientY/height-1,-1,1)
},{passive:true})
document.addEventListener('pointerleave',()=>{ targetX = targetY = 0 })
initialize()
