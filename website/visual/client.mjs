import { group, variants, paperPlan } from './bell.mjs'
import { initialState, plate, joinFrame } from './draw.mjs'
import { reading } from './readings.mjs'
import { paintModel, initial } from './directions.mjs'

const $ = (s, node = document) => node.querySelector(s)
const all = (s, node = document) => [...node.querySelectorAll(s)]
const reduce = matchMedia('(prefers-reduced-motion: reduce)')
const desktop = matchMedia('(min-width: 62rem) and (min-height: 37rem)')
const clamp = (v, l, h) => Math.max(l, Math.min(v, h))

function cube() {
  const target = $('.model-cube')
  const canvas = $('canvas', target)
  const ctx = canvas.getContext('2d')
  if (!ctx) {
    $('[data-reset-cube]').hidden = true
    return
  }
  let pose = { ...initial }
  let stamp = 0,
    drag = null,
    dirty = true,
    visible = false
  function redraw() {
    stamp = 0
    if (!visible || document.hidden || !dirty) return
    const box = target.getBoundingClientRect()
    if (!box.width) return
    const pixels = clamp(Math.round(box.width * Math.min(2, window.devicePixelRatio || 1)), 500, 1600)
    if (canvas.width !== pixels || canvas.height !== pixels) canvas.width = canvas.height = pixels
    paintModel(ctx, pose, pixels, drag ? 0.72 : 1)
    canvas.hidden = false
    $('img', target).hidden = true
    dirty = false
  }
  function invalidate() {
    dirty = true
    if (!stamp && visible && !document.hidden) stamp = requestAnimationFrame(redraw)
  }
  function step(x, y) {
    pose.yaw += x
    pose.pitch = clamp(pose.pitch + y, -Math.PI / 2, Math.PI / 2)
    invalidate()
  }
  const reset = () => {
    pose = { ...initial }
    invalidate()
  }
  $('[data-reset-cube]').addEventListener('click', reset)
  canvas.addEventListener('keydown', event => {
    const d = event.shiftKey ? 0.32 : 0.12
    if (event.key === 'ArrowRight') step(d, 0)
    else if (event.key === 'ArrowLeft') step(-d, 0)
    else if (event.key === 'ArrowDown') step(0, d)
    else if (event.key === 'ArrowUp') step(0, -d)
    else if (event.key === 'Home') reset()
    else return
    event.preventDefault()
  })
  canvas.addEventListener('pointerdown', event => {
    if (!event.isPrimary || event.button !== 0 || drag) return
    drag = {
      id: event.pointerId,
      x: event.clientX,
      y: event.clientY,
      ratio: 4 / canvas.clientWidth,
      active: event.pointerType !== 'touch',
    }
    canvas.setPointerCapture(event.pointerId)
  })
  canvas.addEventListener('pointermove', event => {
    if (event.pointerId !== drag?.id) return
    const x = event.clientX - drag.x,
      y = event.clientY - drag.y
    if (!drag.active && Math.abs(x) < Math.max(Math.abs(y), 5)) return
    drag.active = true
    drag.x = event.clientX
    drag.y = event.clientY
    step(x * drag.ratio, y * drag.ratio)
  })
  for (const name of ['pointerup', 'pointercancel', 'lostpointercapture'])
    canvas.addEventListener(name, event => {
      if (event.pointerId === drag?.id) {
        drag = null
        invalidate()
      }
    })
  new IntersectionObserver(([entry]) => {
    visible = entry.isIntersecting
    if (visible) invalidate()
  }).observe(target)
  new ResizeObserver(invalidate).observe(target)
  document.addEventListener('visibilitychange', invalidate)
}
cube()

const state = initialState()
const stages = all('[data-step]')
const jumps = all('.walk-jumps a')
const desk = $('.walk-desk')
desk.setAttribute('aria-hidden', 'true')
let current = -1,
  frame = 0,
  joining = 0
const copyToDesk = part => {
  if (!desktop.matches) return
  desk.replaceChildren($('figure', part).cloneNode(true))
  desk.dataset.mode = part.dataset.step
}
function cancelJoin() {
  if (joining) cancelAnimationFrame(joining)
  joining = 0
}
function animateJoin(part, reverse = false) {
  const stage = $('.plate-stage', desk)
  const start = performance.now()
  function tick(now) {
    const t = clamp((now - start) / 820, 0, 1)
    if (t >= 1 || !desktop.matches || reduce.matches || document.hidden) {
      joining = 0
      copyToDesk(part)
      return
    }
    const p = t * t * (3 - 2 * t)
    stage.innerHTML = joinFrame(reverse ? 1 - p : p)
    joining = requestAnimationFrame(tick)
  }
  tick(start)
}
function select(index, force = false) {
  if (current === index && !force) return
  const prior = current
  current = index
  const part = stages[index]
  cancelJoin()
  copyToDesk(part)
  jumps.forEach((a, i) => {
    if (i === index) a.setAttribute('aria-current', 'step')
    else a.removeAttribute('aria-current')
  })
  if (reduce.matches || !desktop.matches || prior < 0 || force) return
  const from = stages[prior].dataset.step,
    to = part.dataset.step
  if ((from === 'join' && to === 'graph') || (from === 'graph' && to === 'join'))
    animateJoin(part, to === 'join')
  else if (!['rules', 'plan', 'join'].includes(from) || !['rules', 'plan', 'join'].includes(to)) {
    $('figure', desk).animate(
      [
        { opacity: 0.34, transform: 'translateY(8px)' },
        { opacity: 1, transform: 'none' },
      ],
      { duration: 255, easing: 'ease-out' }
    )
  }
}
function track() {
  frame = 0
  const line = innerHeight * 0.47
  let index = 0
  for (let i = 1; i < stages.length && stages[i].getBoundingClientRect().top <= line; i++) index = i
  select(index)
}
function schedule() {
  if (!frame) frame = requestAnimationFrame(track)
}
function update(part) {
  const mode = part.dataset.step
  for (const el of all('[data-bind]', part)) {
    const key = el.dataset.bind
    const value =
      key === 'color'
        ? state.plan[state.focus]
        : key === 'one'
          ? variants[state.branch][0]
          : key === 'eleven'
            ? variants[state.branch][1]
            : key === 'flip'
              ? Number(state.flip)
              : state[key]
    if (el.type === 'radio') el.checked = el.value === String(value)
    else el.value = value
    if (el.type === 'range') {
      const label = String(value + 1).padStart(2, '0')
      $(`[data-value="${key}"]`, part).textContent = label
      el.setAttribute('aria-valuetext', value + 1 + ' of ' + (Number(el.max) + 1))
    }
  }
  if (mode === 'face') {
    const button = $('[data-member]', part)
    button.disabled = group(state.miss).length <= 1
  }
  $('.plate-stage', part).innerHTML = plate(mode, state)
  const block = $('.walk-readout', part)
  if (block) block.innerHTML = reading(mode, state)
  if (desktop.matches && stages[current] === part) {
    cancelJoin()
    copyToDesk(part)
  }
}
for (const [index, part] of stages.entries()) {
  const controls = $('.walk-controls', part)
  if (!controls) continue
  controls.addEventListener('input', event => {
    const el = event.target
    const key = el.dataset.bind
    const n = Number(el.value)
    if (key === 'one' || key === 'eleven') {
      const settings = variants[state.branch].slice()
      settings[key === 'one' ? 0 : 1] = el.value
      state.branch = variants.findIndex(v => v[0] === settings[0] && v[1] === settings[1])
    } else if (key === 'color') state.plan[state.focus] = n
    else if (key === 'flip') state.flip = Boolean(n)
    else if (key === 'miss') {
      state.miss = n
      state.member = 0
    } else if (['test', 'focus', 'chance', 'graph'].includes(key)) state[key] = n
    else return
    select(index)
    update(part)
  })
  controls.addEventListener('focusin', () => select(index))
  $('[data-restore]', part)?.addEventListener('click', () => {
    select(index)
    state.plan = paperPlan.slice()
    state.focus = 11
    update(part)
  })
  $('[data-member]', part)?.addEventListener('click', () => {
    select(index)
    state.member = (state.member + 1) % group(state.miss).length
    update(part)
  })
  update(part)
}
$('.walk-grid').addEventListener('click', event => {
  const input = event.target.closest('[data-input]')
  const miss = event.target.closest('[data-select-miss]')
  if (input) {
    state.focus = Number(input.dataset.input)
    state.plan[state.focus] = (state.plan[state.focus] + 1) % 4
    update($('#plan'))
  } else if (miss) {
    state.miss = Number(miss.dataset.selectMiss)
    state.member = 0
    update($('#face'))
  }
})
desktop.addEventListener('change', () => {
  cancelJoin()
  desk.replaceChildren()
  select(Math.max(0, current), true)
  schedule()
})
reduce.addEventListener('change', () => select(Math.max(0, current), true))
document.addEventListener('visibilitychange', () => select(Math.max(0, current), true))
addEventListener('scroll', schedule, { passive: true })
addEventListener('resize', schedule)
new ResizeObserver(schedule).observe($('.walk-text'))
document.fonts.ready.then(schedule)
track()
document.documentElement.classList.add('argument-ready')
