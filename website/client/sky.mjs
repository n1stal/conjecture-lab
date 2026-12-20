// Orthographic projection of ellipses with a common focus at the sun.
// The eccentric anomaly is obtained from Kepler's equation, M = E - e sin E.
const canvas = document.querySelector('.orbits')
const ctx = canvas.getContext('2d')
const button = document.querySelector('.motion-control')
const reduce = matchMedia('(prefers-reduced-motion: reduce)')
const narrow = matchMedia('(max-width:760px)')
const { PI, sin, cos, sqrt } = Math
const tau = PI * 2
const tracks = [
  // semimajor axis, eccentricity, inclination, node angle, initial mean anomaly
  [.202, .22, 1.24, -.42, 3.93],
  [.162, .32, 1.16, .43, .28],
  [.120, .25, .91, -.87, 2.26],
]
let width, height, sunX, sunY, scale, dpr
let paused = reduce.matches, visible = true, elapsed = 0, last = 0, frame = 0
function measure() {
  width = canvas.clientWidth
  height = canvas.clientHeight
  const img = document.querySelector('.horizon')
  dpr = Math.min(2, devicePixelRatio)
  canvas.width = width*dpr
  canvas.height = height*dpr
  ctx.setTransform(dpr,0,0,dpr,0,0)
  const w = Math.max(width,img.clientHeight*1942/809)
  const h = w*809/1942
  const align = narrow.matches ? .84 : .70
  sunX = w*.79 + (width-w)*align
  sunY = h*.465 + (img.clientHeight-h)*.5 + (height-img.clientHeight)
  scale = narrow.matches ? Math.min(width*1.52,640) : width
  draw()
}
function draw() {
  ctx.clearRect(0,0,width,height)
  ctx.save()
  ctx.translate(sunX,sunY)
  tracks.forEach(([a, e, inc, tilt, initial], index) => {
    const radius = scale*a, b = radius * sqrt(1 - e*e)*cos(inc)
    const m = initial + elapsed*.13*(.16/a)**1.5
    let anomaly = m
    for (let i = 0; i < 4; i++) anomaly -= (anomaly - e*sin(anomaly) - m)/(1-e*cos(anomaly))
    ctx.save()
    ctx.rotate(tilt)
    ctx.translate(-radius*e,0)
    ctx.strokeStyle = '#fff'
    ctx.lineWidth = .85
    ctx.globalAlpha = [.58,.47,.44][index]
    ctx.beginPath()
    ctx.ellipse(0,0,radius,b,0,0,tau)
    ctx.stroke()
    ctx.translate(radius*cos(anomaly),b*sin(anomaly))
    ctx.globalAlpha = .86
    ctx.beginPath()
    ctx.arc(0,0,index === 0 ? 8 : 6,0,tau)
    ctx.stroke()
    ctx.globalAlpha = 1
    ctx.shadowColor = '#fff7df'
    ctx.shadowBlur = 10*dpr
    ctx.fillStyle = '#fffef3'
    ctx.beginPath()
    ctx.arc(0,0,index === 0 ? 3.6 : 2.8,0,tau)
    ctx.fill()
    ctx.restore()
  })
  ctx.restore()
}
function tick(t) {
  if (last) elapsed += Math.min(.06,(t-last)/1000)
  last = t
  draw()
  frame = requestAnimationFrame(tick)
}
function playback() {
  cancelAnimationFrame(frame)
  last = 0
  button.classList.toggle('paused',paused)
  button.setAttribute('aria-label', paused ? 'Play orbit animation' : 'Pause orbit animation')
  if (visible && !paused && !document.hidden && !film?.open) frame = requestAnimationFrame(tick)
}
const film = document.querySelector('.film')
if (film) {
  const video = film.querySelector('video')
  document.querySelector('.play-film').addEventListener('click', event => {
    event.preventDefault()
    film.showModal()
    playback()
    video.play().catch(() => video.focus())
  })
  film.addEventListener('close', () => { video.pause(); playback() })
}
if (ctx) {
  button.addEventListener('click', () => { paused = !paused; playback() })
  new ResizeObserver(measure).observe(canvas)
  new IntersectionObserver(([item]) => { visible = item.isIntersecting; playback() }).observe(canvas)
  reduce.addEventListener('change', () => { paused = reduce.matches; playback() })
  document.addEventListener('visibilitychange',playback)
  measure()
  playback()
} else button.hidden = true
