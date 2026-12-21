import { test } from 'node:test'
import assert from 'node:assert/strict'
import { areas, diskBest, overlap, geometry, ellipse } from './ellipse.mjs'

const close = (a, b, tol = 1e-10) => assert(Math.abs(a - b) < tol, 'got ' + a + ', expected ' + b)

// Independent quadrature in vertical slices. A sine substitution avoids the
// square-root singularity at the tips. No disk sectors or polygon clipping.
function vertical(area, ratio, offset, angle) {
  const x = (area * ratio) / Math.PI,
    y = area / (Math.PI * ratio)
  const c = Math.cos((angle * Math.PI) / 180),
    s = Math.sin((angle * Math.PI) / 180)
  const width = Math.sqrt(x * c * c + y * s * s)
  const slope = ((x - y) * s * c) / width
  const depth = area / Math.PI / width
  const lo = Math.asin(Math.max(-1, (-1 - offset) / width))
  const hi = Math.asin(Math.min(1, (1 - offset) / width))
  const d = (hi - lo) / 16384
  let sum = 0
  for (let i = 0; i < 16384; i++) {
    const t = lo + d * (i + 0.5)
    const m = Math.sin(t) * slope,
      r = depth * Math.cos(t)
    sum += Math.max(0, Math.min(m + r, 1) - Math.max(m - r, -1)) * width * Math.cos(t)
  }
  return sum * d
}

test('the inner, equal-area and outer disks attain the stated best overlap', () => {
  close(diskBest(4), 3.637816124780199)
  for (const [i, area] of areas.entries()) {
    for (const angle of [-45, -27, 0, 9, 38, 45]) {
      const best = geometry({ size: i, shape: 100, position: 0, turn: angle })
      close(best.common, best.best)
      close(best.error, area + 4 - 2 * best.best)
      assert.equal(best.optimal, true)
      assert.equal(best.unique, i >= 1 && i <= 3)
      if (!best.unique) {
        close(overlap(area, 1, best.room, angle).common, best.best)
        assert(overlap(area, 1, best.room + 0.01, angle).common < best.best)
      } else {
        assert(overlap(area, 1, 0.05, angle).common < best.best)
      }
    }
  }
})

test('clipped ellipse agrees with vertical slices, reflection and fixed-area symmetry', () => {
  for (const area of areas)
    for (const shape of [100, 109, 146, 160]) {
      for (const d of [0, 0.16, 0.3, 0.5])
        for (const turn of [-45, -28, 0, 9, 33]) {
          const ratio = shape / 100
          const { a, b, common, error } = overlap(area, ratio, d, turn)
          close(Math.PI * a * b, area)
          close(common, vertical(area, ratio, d, turn), 1e-7)
          close(common, overlap(area, ratio, -d, turn).common)
          close(common, overlap(area, ratio, d, -turn).common)
          close(common, overlap(area, 1 / ratio, d, 90 + turn).common)
          assert(common > 0 && common <= diskBest(area) + 1e-10 && error >= 0)
        }
    }
  assert(ellipse.workspace().includes('3.431'))
  assert(ellipse.workspace().includes('1.138'))
})
