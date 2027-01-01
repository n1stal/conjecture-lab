const article = document.querySelector('.reader-article')
const sections = [...article.querySelectorAll('.reader-section')]
const links = [...article.querySelectorAll('[data-chapter]')]
const progress = article.querySelector('.reader-progress')
const menu = article.querySelector('.reader-toc-mobile')
const locationLabel = menu.querySelector('[data-current-chapter]')
const reduced = matchMedia('(prefers-reduced-motion: reduce)')
let current
let scheduled = false

// The engraved cover stores the orthogonal projection of each ellipse as an
// SVG matrix. Together with the three omitted z coordinates, it specifies
// both axes and the centre in 3D. Tilt those vectors only while in view.
function mountPlate(svg) {
  const layer = svg.querySelector('g')
  const rings = [...layer.children].map((node, order) => {
    const { a, b, c, d, e, f } = node.transform.baseVal.getItem(0).matrix
    const [u, v, w] = node.dataset.z.split(' ').map(Number)
    return { node, order, major: [a, b, u], minor: [c, d, v], center: [e, f, w], depth: w }
  })
  let pitch = 0, yaw = 0, pointerX = 0, pointerY = 0, turn = 0
  let frame, lastTime, visible = false

  function draw(time) {
    frame = null
    if (!visible && !reduced.matches) return
    const step = reduced.matches ? 1 : 1 - Math.exp(-Math.max(1, time - lastTime) / 105)
    lastTime = time
    const goalX = reduced.matches ? 0 : turn * .12 + pointerY * .13
    const goalY = reduced.matches ? 0 : turn * .24 + pointerX * .16
    const done = Math.abs(goalX - pitch) + Math.abs(goalY - yaw) < .001
    pitch = done ? goalX : pitch + (goalX - pitch) * step
    yaw = done ? goalY : yaw + (goalY - yaw) * step

    const a = Math.cos(pitch), b = Math.sin(pitch), c = Math.cos(yaw), d = Math.sin(yaw)
    function project([x, y, z], matrix) {
      const w = z * c - x * d
      matrix.push((x * c + z * d).toFixed(2), (y * a - w * b).toFixed(2))
      return w * a + y * b
    }
    for (const ring of rings) {
      const matrix = []
      project(ring.major, matrix)
      project(ring.minor, matrix)
      ring.depth = project(ring.center, matrix)
      ring.node.setAttribute('transform', 'matrix(' + matrix.join(' ') + ')')
    }
    // Break ties in the original order so returning to rest is deterministic.
    rings.sort((u, v) => u.depth - v.depth || u.order - v.order)
    rings.forEach(({ node }, i) => {
      if (layer.children[i] !== node) layer.insertBefore(node, layer.children[i])
    })
    if (!done && !reduced.matches) frame = requestAnimationFrame(draw)
  }
  function schedule() {
    if (frame) return
    lastTime = performance.now() - 16
    frame = requestAnimationFrame(draw)
  }
  const cover = svg.closest('.reader-head')
  cover.addEventListener('pointermove', event => {
    if (reduced.matches || event.pointerType === 'touch') return
    const rect = cover.getBoundingClientRect()
    pointerX = 2 * (event.clientX - rect.left) / rect.width - 1
    pointerY = 1 - 2 * (event.clientY - rect.top) / rect.height
    schedule()
  })
  cover.addEventListener('pointerleave', () => {
    pointerX = pointerY = 0
    if (!reduced.matches) schedule()
  })
  reduced.addEventListener('change', schedule)
  return () => {
    if (reduced.matches) return
    const rect = svg.getBoundingClientRect()
    const wasVisible = visible
    visible = rect.bottom > 0 && rect.top < innerHeight
    const angle = Math.max(0, Math.min(1, -rect.top / rect.height + .2))
    if (visible && (turn !== angle || (!wasVisible && (pitch || yaw)))) {
      turn = angle
      schedule()
    }
  }
}

const movePlate = mountPlate(article.querySelector('.reader-engraving'))
let pinned, layoutWidth = innerWidth

function update() {
  scheduled = false
  // Reflow can move a heading by thousands of pixels on rotation. Keep
  // the reader on a heading they deliberately opened, but leave ordinary
  // reading, browser scroll restoration and height-only changes alone.
  if (layoutWidth !== innerWidth && pinned && location.hash === '#' + pinned.id &&
      !menu.open && !document.querySelector('dialog[open]')) {
    pinned.scrollIntoView({ block: 'start', behavior: 'instant' })
  }
  layoutWidth = innerWidth
  const { top, height } = article.getBoundingClientRect()
  const fraction = Math.min(1, Math.max(0, -top / Math.max(1, height - innerHeight)))
  const threshold = Math.min(170, Math.max(92, innerHeight * .2))
  const atEnd = scrollY + innerHeight >= document.documentElement.scrollHeight - 1
  const visible = atEnd ? sections.at(-1) :
    sections.findLast(chapter => chapter.getBoundingClientRect().top <= threshold)
  const next = visible ?? sections[0]
  pinned = location.hash === '#' + next.id &&
    Math.abs(next.getBoundingClientRect().top - parseFloat(getComputedStyle(next).scrollMarginTop)) < 2
    ? next : null

  movePlate()
  progress.style.transform = 'scaleX(' + fraction + ')'
  const percent = String(Math.round(fraction * 100))
  if (progress.getAttribute('aria-valuenow') !== percent) progress.setAttribute('aria-valuenow', percent)
  const label = visible ? visible.querySelector('h2').textContent : 'In this article'
  if (locationLabel.textContent !== label) locationLabel.textContent = label
  if (current === next) return
  current = next
  for (const link of links) {
    if (link.dataset.chapter === current.id) link.setAttribute('aria-current', 'location')
    else link.removeAttribute('aria-current')
  }
}

function scheduleUpdate() {
  if (scheduled) return
  scheduled = true
  requestAnimationFrame(update)
}

// A resize can happen before the first scroll frame records the new heading.
// Remember the click even when the reader opens the same fragment again.
for (const link of links) {
  link.addEventListener('click', event => {
    if (event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return
    pinned = document.getElementById(link.dataset.chapter)
  })
}

function closeMenu(event) {
  if (menu.open && !menu.contains(event.target)) menu.open = false
}
document.addEventListener('pointerdown', closeMenu)
document.addEventListener('focusin', closeMenu)
menu.addEventListener('toggle', () => {
  // When opened near the foot of the cover, bring the whole list into view.
  if (menu.open && menu.querySelector('.reader-chapters').getBoundingClientRect().bottom > innerHeight) {
    menu.closest('.reader-toc').scrollIntoView({ block: 'start', behavior: 'instant' })
  }
})
menu.addEventListener('click', event => {
  if (event.target.closest('a')) menu.open = false
})
menu.addEventListener('keydown', event => {
  if (menu.open && event.key === 'Escape') {
    menu.open = false
    menu.querySelector('summary').focus()
  }
})

// Store one reading preference, never a browsing history. Keep a chapter
// anchored when increasing the type size from the desktop margin.
const preference = 'lab-reader-size'
const scaleButtons = [...article.querySelectorAll('[data-scale]')]
let size = 100
function setSize(value) {
  size = [90, 100, 110, 120, 130].includes(value) ? value : 100
  article.style.setProperty('--reader-scale', size / 100)
  for (const button of scaleButtons) {
    const delta = Number(button.dataset.scale)
    button.disabled = delta < 0 && size === 90 || delta > 0 && size === 130
    if (!delta) {
      button.textContent = size + '%'
      button.setAttribute('aria-label', 'Reset text size, ' + size + '%')
    }
  }
}

try { setSize(Number(localStorage.getItem(preference))) } catch { setSize(100) }
for (const button of scaleButtons) {
  button.addEventListener('click', () => {
    const delta = Number(button.dataset.scale)
    const previousTop = current.getBoundingClientRect().top
    setSize(delta ? size + delta * 10 : 100)
    if (previousTop < innerHeight * .3) {
      scrollBy({ top: current.getBoundingClientRect().top - previousTop, behavior: 'instant' })
    }
    try { localStorage.setItem(preference, size) } catch { /* The in-page setting still works. */ }
    scheduleUpdate()
  })
}

window.addEventListener('scroll', scheduleUpdate, { passive: true })
window.addEventListener('resize', scheduleUpdate)
window.addEventListener('pageshow', scheduleUpdate)
new ResizeObserver(scheduleUpdate).observe(article)
update()
