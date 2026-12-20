import { cumulative, intervals, trials, budgetFormula, budgetSummary, number, camera, point, pose } from './index.mjs'

const reduce = matchMedia('(prefers-reduced-motion: reduce)')
const clamp = t => Math.max(0, Math.min(1, t))

// Precompute the radial light profile. One buffered draw keeps 11,987 additive
// glows affordable on small screens and needs no GPU or external renderer.
function lightProfile() {
  return Float32Array.from({ length: 512 }, (_, i) => {
    const d = i / 64
    return .94 * Math.exp(-1.2 * d * d) + .09 * Math.exp(-.4 * d)
  })
}

function mountRibbon(figure, compare) {
  const canvas = figure.querySelector('canvas')
  const ctx = canvas.getContext('2d')
  if (!ctx) return
  const profile = lightProfile()
  let image
  const swap = figure.querySelector('.hp-fold')
  const inspect = figure.querySelector('.hp-unfold')
  const jump = figure.querySelector('.hp-compare')
  const caption = figure.querySelector('.hp-caption')
  const controls = inspect.querySelector('fieldset')
  const size = cumulative.at(-1).extra
  const dots = new Float32Array(size * 7)
  const columns = 12
  const rows = Math.ceil(Math.max(...intervals.map(d => d.extra)) / columns)
  let idx = 0
  for (const [band, { extra }] of intervals.entries()) {
    for (let n = 0; n < extra; n++) {
      const [x, y, z] = point(band, n, extra)
      // Each byte has a permanent position on both the ribbon and the plot.
      const bx = (band + .125 + .75 * (n % columns + .5) / columns) / intervals.length
      const by = .86 - .63 * (Math.floor(n / columns) + .5) / rows
      dots.set([x, y, z, bx, by, band, (idx * .61803398875) % 1], idx)
      idx += 7
    }
  }

  let progress = 0, heading = 0, elevation = 0, scroll = 0
  let targetYaw = 0, targetPitch = 0, targetScroll = 0
  let unfolded = false
  let band = 0
  let frame = 0, previous = 0, visible = true
  let intro = reduce.matches ? 0 : 1
  const screen = []
  function draw() {
    const w = canvas.width
    const opening = intro * intro * (3 - 2 * intro)
    const project = camera(
      pose[0] + elevation + scroll * .77 + opening * .52,
      pose[1] + heading - scroll * .45 - opening * .42,
      pose[2] - scroll * .64 - opening * .22,
    )
    if (!image || image.width !== w) image = ctx.createImageData(w, w)
    const pixels = image.data
    pixels.fill(0)
    for (let i = 0; i < dots.length; i += 7) {
      project(dots[i], dots[i + 1], dots[i + 2], screen)
      const lane = dots[i + 5], variation = dots[i + 6]
      const d = screen[2]
      const a = clamp((progress - lane * .016) / .84)
      const blend = a * a * (3 - 2 * a)
      const x = screen[0] + (dots[i + 3] - screen[0]) * blend
      const y = screen[1] + (dots[i + 4] - screen[1]) * blend
      const lit = clamp(.15 + (.45 + .48 * d) ** 2 + variation * .31)
      const light = lit + ((band === lane ? 1 : .65) - lit) * blend
      const warmth = 1 - (.5 - .5 * Math.cos(lane * .49 - 1.95 + d * 1.8)) * (1 - blend)
      const red = (232 + 23 * warmth) * light
      const green = (114 + 124 * light) * light
      const blue = (176 - (126 - 145 * light) * warmth) * light
      const r = (.00168 + .00078 * variation) / (1 - d * .2)
      const radius = w * (r + (.00194 - r) * blend)
      const inv = 64 / (radius * radius)
      const cx = x * w, cy = y * w, reach = radius * 2.8
      const x0 = Math.ceil(cx - reach), x1 = Math.floor(cx + reach)
      const y0 = Math.ceil(cy - reach), y1 = Math.floor(cy + reach)
      for (let py = y0; py <= y1; py++) {
        const dy = (py - cy) * (py - cy)
        let offset = (py * w + x0) * 4
        for (let px = x0; px <= x1; px++, offset += 4) {
          const index = (((px - cx) * (px - cx) + dy) * inv) | 0
          if (index >= profile.length) continue
          const amount = profile[index]
          pixels[offset] += red * amount
          pixels[offset + 1] += green * amount
          pixels[offset + 2] += blue * amount
          pixels[offset + 3] = 255
        }
      }
    }
    ctx.putImageData(image, 0, 0)
  }

  // The animation settles completely. No continuous render loop or scroll lock.
  function schedule() {
    if (!frame && visible && !document.hidden) frame = requestAnimationFrame(tick)
  }
  function tick(now) {
    frame = 0
    const dt = previous ? Math.min((now - previous) / 1000, .08) : .016
    const step = reduce.matches ? 1 : 1 - Math.exp(-dt * 6.8)
    const end = unfolded ? 1 : 0
    const duration = reduce.matches ? 1 : dt / .85
    progress += Math.sign(end - progress) * Math.min(duration, Math.abs(end - progress))
    heading += (targetYaw - heading) * step
    elevation += (targetPitch - elevation) * step
    scroll += (targetScroll - scroll) * step
    intro = reduce.matches ? 0 : Math.max(0, intro - dt / 2.2)
    draw()
    const active = progress !== end || (!unfolded && (intro > 0 ||
      Math.abs(targetYaw - heading) + Math.abs(targetPitch - elevation) + Math.abs(targetScroll - scroll) > .001))
    previous = active ? now : 0
    if (active) schedule()
  }

  function sizeCanvas() {
    // More than two samples per CSS pixel costs frames on high-density phones.
    const density = Math.max(1.5, Math.min(2, devicePixelRatio))
    const w = Math.min(960, Math.round(canvas.clientWidth * density))
    if (w && canvas.width !== w) {
      canvas.width = canvas.height = w
      schedule()
    }
  }
  function selectBand() {
    band = Number(controls.querySelector('input:checked').value)
    const row = intervals[band]
    jump.querySelector('span').textContent = `Compare interval ${band + 1}`
    inspect.querySelector('.hp-band-detail').textContent =
      `Interval ${band + 1} · ${number(row.extra)} extra bytes`
    schedule()
  }
  function onScroll() {
    if (reduce.matches || !visible || unfolded) return
    const rect = figure.getBoundingClientRect()
    const value = clamp(-rect.top / rect.height)
    if (value === targetScroll) return
    targetScroll = value
    schedule()
  }
  function reset() {
    targetYaw = targetPitch = 0
    schedule()
  }

  selectBand()
  sizeCanvas()
  draw()
  figure.querySelector('.hp-etch').setAttribute('hidden', '')
  swap.hidden = false
  controls.addEventListener('change', selectBand)
  controls.addEventListener('keydown', event => {
    if (event.key === 'Escape') {
      swap.click()
      swap.focus()
    }
  })
  jump.addEventListener('click', () => compare(band))
  swap.addEventListener('click', event => {
    unfolded = !unfolded
    swap.setAttribute('aria-expanded', String(unfolded))
    swap.querySelector('span').textContent = unfolded ? 'Show ribbon' : 'Show intervals'
    inspect.hidden = jump.hidden = !unfolded
    caption.hidden = unfolded
    if (unfolded && !event.detail) controls.querySelector('input:checked').focus()
    intro = 0
    onScroll()
    reset()
  })
  canvas.addEventListener('pointermove', event => {
    if (reduce.matches || unfolded || event.pointerType === 'touch') return
    const bounds = canvas.getBoundingClientRect()
    targetPitch = .7 * ((event.clientY - bounds.top) / bounds.height - .5)
    targetYaw = .85 * ((event.clientX - bounds.left) / bounds.width - .5)
    schedule()
  })
  canvas.addEventListener('pointerleave', reset)
  window.addEventListener('scroll', onScroll, { passive: true })
  reduce.addEventListener('change', () => { targetScroll = 0; reset() })
  document.addEventListener('visibilitychange', schedule)
  new ResizeObserver(sizeCanvas).observe(canvas)
  new IntersectionObserver(([entry]) => {
    visible = entry.isIntersecting
    if (visible) { onScroll(); schedule() }
  }).observe(figure)
}

function markSection(root) {
  const links = [...root.querySelectorAll('.hp-contents a')]
  const sections = links.map(a => root.querySelector(a.hash))
  let active = -1
  function mark() {
    const boundary = Math.max(68, innerHeight * .28)
    const next = sections.findLastIndex(section => section.getBoundingClientRect().top <= boundary)
    if (active === next) return
    links[active]?.removeAttribute('aria-current')
    links[next]?.setAttribute('aria-current', 'location')
    active = next
  }
  window.addEventListener('scroll', mark, { passive: true })
  window.addEventListener('resize', mark)
  mark()
}

function mountStudy(root) {
  const find = selector => root.querySelector(selector)
  const set = (key, text) => { find(`[data-hp="${key}"]`).textContent = text }
  const slider = find('input[type="range"]')
  const plot = find('.hp-plot')
  const total = find('.hp-total')
  const bars = find('.hp-interval')
  const prev = find('[data-hp-step="-1"]')
  const next = find('[data-hp-step="1"]')
  const individual = () => find('input[name="hp-mode"]:checked').value === 'interval'

  function showReading() {
    const single = individual()
    const step = slider.valueAsNumber
    const row = (single ? intervals : cumulative)[step - 1]
    total.hidden = single
    bars.hidden = !single
    for (const layer of [total, bars]) {
      layer.querySelectorAll('i').forEach((mark, i) => mark.classList.toggle('hp-current', i === step - 1))
    }
    root.querySelectorAll('.hp-table tbody tr').forEach((tr, i) => tr.classList.toggle('hp-selected', i === step - 1))
    const dot = total.querySelector('.hp-current')
    const guide = total.querySelector('.hp-guide')
    guide.style.left = dot.style.left
    guide.style.height = dot.style.bottom
    slider.style.setProperty('--progress', `${100 * (step - 1) / (intervals.length - 1)}%`)
    prev.disabled = step === 1
    next.disabled = step === intervals.length
    set('position', `${step} / ${intervals.length}`)
    set('extra', `+${number(row.extra)}`)
    set('offsets', `${number(row.start)}–${number(row.end)}`)
    for (const key of ['size', 'control', 'arm1']) set(key, `${number(row[key])} B`)
    const reading = `${single ? 'Interval' : 'Through interval'} ${step} of ${intervals.length}. ${number(row.size)} bytes of redirects, from offset ${number(row.start)} to ${number(row.end)}. Original model ${number(row.control)} bytes, smaller model ${number(row.arm1)} bytes. ${number(row.extra)} extra bytes.`
    slider.setAttribute('aria-valuetext', reading)
    if (root.classList.contains('hp-ready') && document.activeElement !== slider) set('reading', reading)
  }

  slider.addEventListener('input', showReading)
  find('.hp-views').addEventListener('change', showReading)
  for (const button of [prev, next]) {
    button.addEventListener('click', () => {
      slider.valueAsNumber += Number(button.dataset.hpStep)
      showReading()
    })
  }
  // The range and arrow buttons offer the same selection as a tap on the plot.
  function inspectPlot(event) {
    const { left, width } = plot.getBoundingClientRect()
    const selected = (event.clientX - left) / width * cumulative.at(-1).size
    const single = individual()
    const index = cumulative.findIndex((d, i) =>
      selected <= (single ? d.size : (d.size + (cumulative[i + 1]?.size ?? d.size)) / 2))
    const value = index < 0 ? intervals.length : index + 1
    if (slider.valueAsNumber === value) return
    slider.valueAsNumber = value
    showReading()
  }
  plot.addEventListener('pointerdown', event => {
    if (!event.isPrimary || event.button) return
    plot.setPointerCapture(event.pointerId)
    inspectPlot(event)
  })
  plot.addEventListener('pointermove', event => {
    if (plot.hasPointerCapture(event.pointerId)) inspectPlot(event)
  })

  function showBudget() {
    const id = find('input[name="hp-trial"]:checked').value
    const trial = trials.find(row => row.id === id)
    const bar = find('.hp-scale div')
    bar.classList.toggle('hp-loss', trial.saved < 0)
    bar.style.transform = `scaleX(${trial.saved / 1_000_000})`
    set('formula', budgetFormula(trial))
    set('margin', budgetSummary(trial))
  }

  find('.hp-budget fieldset').addEventListener('change', showBudget)
  showReading()
  showBudget()
  root.classList.add('hp-ready')
  markSection(root)
  mountRibbon(find('.hp-art'), band => {
    find('input[name="hp-mode"][value="interval"]').checked = true
    slider.valueAsNumber = band + 1
    showReading()
  })
}

document.querySelectorAll('.hp-study').forEach(mountStudy)
