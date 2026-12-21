// A projective drawing of the 13 three-dimensional directions from the
// equality game. Opposite endpoints describe the same ray. Direction 13
// is perpendicular to this entire space, so it has no endpoints here.
import { directions } from './bell.mjs'
const { abs, sqrt, hypot, sin, cos, PI, max, min } = Math
const TAU = 2 * PI
const axes = [
  [1, 0, 0],
  [0, 1, 0],
  [0, 0, 1],
]
const origin = [0, 0, 0]
const mul = (v, s) => v.map(x => s * x)
const add = (v, w) => v.map((x, i) => x + w[i])
const sub = (v, w) => v.map((x, i) => x - w[i])
const lerp = (a, b, t) => add(a, mul(sub(b, a), t))
const dot = (v, w) => v.reduce((sum, x, i) => sum + x * w[i], 0)
const unit = v => mul(v, 1 / hypot(...v))
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
const lamp = unit([-0.48, 0.84, 1.05])
const list = directions.slice(0, 13).map(p => p.slice(0, 3))
export const points = list.flatMap((p, index) =>
  [p, mul(p, -1)].map(v => ({ v, index, dimension: dot(v, v) }))
)
const corners = points.filter(p => p.dimension === 3).map(p => p.v)
const edges = corners.flatMap(a => axes.filter(d => dot(d, a) < 0).map(e => [a, add(a, mul(e, 2))]))
const nrm = v => v.map(x => min(255, max(0, Math.round(x))))
function color(c, a = 1) {
  return 'rgba(' + nrm(c).join(',') + ',' + a + ')'
}
export const initial = { yaw: (-28 * PI) / 180, pitch: (-14 * PI) / 180, roll: -0.12 }
export function camera({ yaw, pitch, roll }) {
  const u = sin(yaw),
    v = cos(yaw),
    p = sin(pitch),
    q = cos(pitch),
    h = sin(roll),
    k = cos(roll)
  const rotate = ([x, y, z]) => {
    const a = v * x + u * z,
      b = v * z - u * x,
      c = q * y - p * b
    return [k * a - h * c, h * a + k * c, p * y + q * b]
  }
  const lens = z => 181 / (1 - z / 16)
  const project = ([x, y, z]) => [360 + x * lens(z), 360 - y * lens(z)]
  return { rotate, lens, project, point: v => project(rotate(v)) }
}

function stroke(ctx, points, color, w = 1, closed = false) {
  ctx.beginPath()
  ctx.moveTo(...points[0])
  for (let i = 1; i < points.length; i++) ctx.lineTo(...points[i])
  if (closed) ctx.closePath()
  ctx.strokeStyle = color
  ctx.lineWidth = w
  ctx.stroke()
}
function circle(ctx, x, y, r, fill, border = null, weight = 1) {
  ctx.beginPath()
  ctx.arc(x, y, r, 0, TAU)
  if (fill) {
    ctx.fillStyle = fill
    ctx.fill()
  }
  if (border) {
    ctx.lineWidth = weight
    ctx.strokeStyle = border
    ctx.stroke()
  }
}
function scale(ink, lift = 1) {
  return ink.map(x => x * lift)
}

const pigment = [
  [25, 46, 89],
  [39, 73, 125],
  [158, 79, 41],
  [30, 61, 106],
]
const glint = [
  [116, 160, 197],
  [195, 221, 233],
  [253, 209, 127],
  [183, 212, 237],
]
const dark = [
  [12, 22, 44],
  [22, 43, 86],
  [89, 40, 22],
  [21, 38, 73],
]
function bead(ctx, x, y, r, kind) {
  const fill = ctx.createRadialGradient(x - 0.4 * r, y - 0.48 * r, 0, x, y, 1.1 * r)
  const base = pigment[kind],
    light = glint[kind]
  fill.addColorStop(0, color(lerp(light, [255, 252, 239], 0.73)))
  fill.addColorStop(0.24, color(light))
  fill.addColorStop(0.55, color(base))
  fill.addColorStop(0.8, color(dark[kind]))
  fill.addColorStop(1, color(lerp(base, light, 0.77)))
  circle(ctx, x, y, r, fill, color(scale(dark[kind], 0.84)), 0.9)
  if (r < 8) return
  ctx.save()
  ctx.beginPath()
  ctx.arc(x, y, r, 0, TAU)
  ctx.clip()
  for (let j = 0; j < 10; j++) {
    const t = j / 9
    ctx.beginPath()
    ctx.arc(x - r * 0.45, y - r * 0.56, (0.52 + 1.15 * t) * r, 0, TAU)
    ctx.strokeStyle = color(light, 0.19 + t * 0.12)
    ctx.lineWidth = 0.85
    ctx.stroke()
  }
  ctx.restore()
}

// The plates are disks perpendicular to the three coordinate axes. Their
// ruled lines and tick marks are projected individually, including depth.
function disk(ctx, camera, index, sign, density) {
  const p = axes[index],
    u = axes[(index + 1) % 3],
    v = axes[(index + 2) % 3]
  const M = (x, y) => camera.point(add(mul(u, x), mul(v, y)))
  const ring = r =>
    Array.from({ length: 97 }, (_, i) => M(r * cos((TAU * i) / 96), r * sign * sin((TAU * i) / 96)))
  const c = [39, 74, 134]
  const alpha = 0.72 + 0.28 * abs(camera.rotate(p)[2])
  const perimeter = ring(1)
  const n = Math.floor(perimeter.length / 2)
  stroke(ctx, perimeter.slice(0, n + 1), color(c, 0.66 * alpha), 1.3)
  for (const rad of [0.54, 0.94, 0.967]) {
    stroke(ctx, ring(rad).slice(0, n + 1), color(c, (rad < 0.6 ? 0.18 : 0.34) * alpha), 0.9)
  }
  const count = 82 * density
  for (let j = 1; j < count; j++) {
    const h = j / count,
      w = sqrt(1 - h * h)
    stroke(ctx, [M(-w, sign * h), M(w, sign * h)], color(c, 0.18 * alpha), 0.84)
  }
  for (let i = 0; i < 60; i++) {
    const a = ((i + 0.5) * PI) / 60,
      s = sin(a) * sign,
      t = cos(a)
    const size = i % 5 === 0 ? 0.08 : 0.031
    stroke(ctx, [M(t, s), M(t * (1 + size), s * (1 + size))], color(c, 0.69 * alpha), 1.1)
  }
}

function rod(ctx, camera, d) {
  const { rotate, project } = camera
  const p = rotate(d),
    kind = dot(d, d)
  const q = project(p)
  const col = kind === 2 ? [119, 65, 41] : [32, 68, 124]
  const v = unit(d),
    e = unit(cross(v, abs(v[2]) > 0.8 ? axes[0] : axes[2]))
  const n = unit(cross(v, e))
  const A = project(origin),
    k = kind === 1 ? 2.45 : kind === 2 ? 1.5 : 1.75
  stroke(ctx, [A, q], color(scale(col, 0.74), 0.9), k * 1.35)
  const r = kind === 1 ? 0.146 : kind === 2 ? 0.087 : 0.116
  const start = mul(v, 0.09),
    tail = mul(v, hypot(...p) - r * 0.79)
  // Tangents to the planes carve a tapering, spindle-shaped bundle of
  // ink around each spoke. Both ends are anchored to the model.
  for (let j = 0; j < 16; j++) {
    const a = (TAU * j) / 16
    const u = add(mul(e, cos(a)), mul(n, sin(a)))
    const light = dot(rotate(u), lamp)
    const strokeColor = lerp(col, glint[kind], 0.34 + 0.42 * light)
    const path = []
    for (let i = 0; i <= 12; i++) {
      const t = i / 12
      const radius = 0.008 + r * 0.7 * sin(t * PI) * (0.6 + t * 0.8)
      path.push(camera.point(add(lerp(start, tail, t), mul(u, radius))))
    }
    stroke(ctx, path, color(strokeColor, 0.72), 1.05)
  }
  const mid = lerp(A, q, 0.84)
  const dx = q[0] - mid[0],
    dy = q[1] - mid[1],
    len = hypot(dx, dy)
  if (len > 3)
    for (let k = 0; k < 4; k++) {
      const j = lerp(mid, q, 0.06 * k)
      const half = 2.5
      stroke(
        ctx,
        [
          [j[0] + (half * dy) / len, j[1] - (half * dx) / len],
          [j[0] - (half * dy) / len, j[1] + (half * dx) / len],
        ],
        color(col, 0.82),
        1
      )
    }
}

export function paintModel(ctx, pose = initial, size = 720, density = 1) {
  ctx.save()
  ctx.setTransform(size / 720, 0, 0, size / 720, 0, 0)
  ctx.clearRect(0, 0, 720, 720)
  const cam = camera(pose),
    { point, rotate } = cam
  ctx.lineCap = 'round'
  ctx.lineJoin = 'round'
  const wire = [36, 66, 119]
  const layers = []
  const layer = (depth, render) => layers.push({ depth, render })
  // Cube edges split at their midpoints, preserving nearer and farther
  // halves as the reader rotates the model.
  for (const [a, b] of edges) {
    const from = rotate(a),
      to = rotate(b)
    for (let i = 0; i < 2; i++) {
      const u = lerp(a, b, i / 2),
        v = lerp(a, b, (i + 1) / 2)
      const depth = lerp(from, to, (i + 0.5) / 2)[2]
      layer(depth - 0.045, () => {
        const alpha = depth > 0 ? 0.74 : 0.39
        stroke(ctx, [point(u), point(v)], color(wire, alpha), depth > 0 ? 1.4 : 1.15)
        const side = unit(lerp(a, b, 0.5))
        for (let j = 1; j < 20; j++) {
          const t = j / 20,
            p = lerp(u, v, t)
          const s = 0.008 + (j % 5 === 0 ? 0.028 : 0.006)
          stroke(ctx, [point(p), point(add(p, mul(side, s)))], color(wire, alpha), 1.0)
        }
      })
    }
  }
  for (let i = 0; i < 3; i++)
    for (const sign of [-1, 1]) {
      layer(0.32 * sign * rotate(axes[(i + 2) % 3])[2], () => disk(ctx, cam, i, sign, density))
    }
  for (const { v, dimension: kind } of points) {
    const z = rotate(v)[2]
    layer(z * 0.5, () => rod(ctx, cam, v))
    layer(z + (kind === 1 ? 0.12 : 0.08), () =>
      bead(ctx, ...point(v), cam.lens(z) * (kind === 1 ? 0.083 : kind === 2 ? 0.051 : 0.064), kind)
    )
  }
  layer(0.04, () => bead(ctx, 360, 360, 21, 0))
  layers.sort((a, b) => a.depth - b.depth)
  for (const { render } of layers) render()
  ctx.restore()
}
