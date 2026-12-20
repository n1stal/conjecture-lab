import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { parseFragment } from 'parse5'
import { atTime, fermi, gap, periods, speeds, trajectory } from './fermi.mjs'
import { renderFigure, renderThumbnail } from './index.mjs'

// Independent reference calculations. Unfold the fixed wall into a line
// between ±ℓ(s). On each stroke bisect against BOTH moving boundaries up
// to the vertex of each gap, with 64 decimal digits and 210 bisections.
// Count a crossing of zero as a physical fixed-wall hit. The production
// solver instead works on [0, ℓ] and uses direct analytic roots.
const checks = [
  {
    speed: 0.65, total: 16, selected: [1, 7],
    end: [0.5346752726580428, 0.910765790486582],
    times: [0.4, 2.0397969752380987, 2.638588427971349, 3.305069265827756,
      3.8345351736346247, 4.7876328886745005, 7.3471238406350405, 8.582061980396986],
  },
  {
    speed: 1.25, total: 41, selected: [7, 8],
    end: [0.2140657644732887, 5.496809041927922],
    times: [0.25, 1.03892780744381, 1.4576527562719366, 1.8364284208349666,
      2.393184309424639, 2.8906037600726, 3.9134184817252753, 4.1202579328078155,
      5.325254012507179, 6.125225554208434, 6.5844297373614955, 7.0978840264776055,
      7.440617322494592, 7.747684915197331, 8.156702606098223, 8.452417934981634,
      8.726462500424965, 9.08781819925219, 9.351687777143546, 9.569650320378448,
      9.807420435957788],
  },
  {
    speed: 4.1, total: 32, selected: [10, 11],
    end: [0.5428613586287573, -0.9137819383058897],
    times: [0.1, 0.3932281116054962, 0.6432525336755209, 0.9541553626406171,
      1.4127224925933834, 1.804302451426833, 2.3656321036575174, 2.846456842070923,
      3.660859510082494, 4.865497873241275, 5.107540864473485, 6.172307352823201,
      6.732678895194284, 7.496644354758979, 8.257808199335733, 8.805445573717106,
      9.720236556114799],
  },
]
const close = (a, b, tol = 1e-11) => assert.ok(Math.abs(a - b) < tol, `${a} vs ${b}`)

test('the three launches match the unfolded reference for every moving-wall hit', () => {
  assert.deepEqual(speeds, checks.map(row => row.speed))
  assert.equal(periods, 10)
  for (const { speed, total, selected, end, times } of checks) {
    const path = trajectory(speed)
    assert.equal(path.events.length, total)
    assert.equal(path.hits.length, times.length)
    path.hits.forEach((hit, i) => close(hit.time, times[i], 1e-8))
    assert.deepEqual(path.hits.flatMap((hit, i) => hit.selected ? [i + 1] : []), selected)
    const result = atTime(path, periods)
    close(result.x, end[0], 1e-8)
    close(result.velocity, end[1], 1e-8)
  }
})

test('free flights stay inside the gap and every reflection reverses relative velocity', () => {
  for (const speed of speeds) {
    const path = trajectory(speed)
    let start = 0, x = 0.5, v = speed
    for (const e of [...path.events, { time: periods }]) {
      // The gap in one stroke is convex quadratic. Check its minimum
      // between events as well as both endpoints, including every knot.
      for (let p = Math.floor(start); p < e.time; p++) {
        const a = Math.max(start, p), b = Math.min(e.time, p + 1)
        const vertex = p + (1 + v) / 2
        for (const t of [a, b, Math.min(b, Math.max(a, vertex))]) {
          const s = t - p, position = x + v * (t - start)
          assert.ok(position >= -1e-11 && position <= .75 + (s - .5) ** 2 + 1e-11)
        }
      }
      if (e.time === periods) break
      assert.ok(e.time > start && Math.abs(e.time - Math.round(e.time)) > .02)
      close(e.x, x + v * (e.time - start))
      close(e.x, e.moving ? gap(e.phase) : 0)
      close(e.phase, e.time % 1)
      close(e.before, v)
      close(e.wall, e.moving ? 2 * e.phase - 1 : 0)
      close(e.before - e.wall, -(e.after - e.wall))
      if (e.moving) {
        assert.ok(e.relative > 0)
        close(e.relative, e.before - e.wall)
      }
      close(atTime(path, e.time - 1e-8).velocity, v)
      close(atTime(path, e.time).velocity, e.after)
      close(atTime(path, e.time).x, e.x)
      start = e.time
      x = e.x
      v = e.after
    }
  }
})

test('the window uses the incoming speed relative to the moving wall', () => {
  const first = trajectory(.65).hits[0]
  close(first.phase, .4)
  close(first.wall, -.2)
  close(first.relative, .85)
  close(first.after, -1.05)
  const { hits } = trajectory(1.25)
  assert.ok(hits[7].wall < hits[7].before && hits[7].before < 0 && hits[7].selected)
  const outgoingRight = trajectory(4.1).hits[9]
  assert.ok(outgoingRight.after > 0 && outgoingRight.after < outgoingRight.wall)
  const edge = trajectory(1, .25).hits[0]
  assert.equal(edge.relative, 1)
  assert.equal(edge.selected, false)
})

test('grazing and restart contacts are excluded without inventing outgoing directions', () => {
  assert.throws(() => trajectory(0, .75), /Grazing/)
  assert.throws(() => trajectory(-1.5), /period boundary/)
  assert.throws(() => trajectory(-.5), /period boundary/)
  assert.throws(() => trajectory(1, 1), /Invalid launch/)
  const path = trajectory(.65)
  assert.throws(() => atTime(path, -1e-3), RangeError)
  assert.throws(() => atTime(path, periods + 1e-3), RangeError)
})

test('the published illustration and static readout describe the reader example', () => {
  const essay = JSON.parse(readFileSync(new URL('../essays/' + fermi.id + '.json', import.meta.url)))
  assert.ok(essay.question.includes('ℓ(t) = 1 − t + t²'))
  assert.match(essay.question, /relative speed lies between 0 and 1|relative speeds between 0 and 1/)
  const paper = readFileSync(new URL('../../papers/' + fermi.id + '/paper.tex', import.meta.url), 'utf8')
  assert.match(paper, /Exclude impacts at knots, tangencies/)
  assert.match(paper, /relative speed and/)
  const html = renderFigure(fermi.id)
  assert.ok(html.includes('4.120') && html.includes('0.630'))
  assert.match(html, /no formal verification or human peer review/)
  assert.equal(html.match(/data-hit="/g).length, 21)
  assert.equal(renderThumbnail(fermi.id).match(/data-hit="/g).length, 21)
  assert.doesNotMatch(html, /data-playing|NaN|undefined|Infinity/)
})

test('the static phase chart plots incoming signed velocities and marks the open window', () => {
  const root = parseFragment(renderFigure(fermi.id))
  const attr = (node, name) => node.attrs?.find(a => a.name === name)?.value
  const visit = function * (node) {
    if (attr(node, 'data-hit') != null) yield node
    for (const child of node.childNodes ?? []) yield * visit(child)
  }
  const markers = [...visit(root)]
  const { hits } = trajectory(1.25)
  assert.equal(markers.length, hits.length)
  for (const [i, node] of markers.entries()) {
    const e = hits[i]
    const [x, y] = attr(node, 'transform').match(/[\d.]+/g).map(Number)
    close(x, 36 + 345 * e.phase, .0051)
    close(y, 346 - 19 * (e.before + 1), .0051)
    assert.equal(node.childNodes.find(n => n.tagName)?.tagName, e.selected ? 'path' : 'circle')
    assert.equal(attr(node, 'stroke') === attr(node, 'fill'), e.time <= 4.5)
    const ring = node.childNodes.find(n => attr(n, 'class') === 'fermi-focus')
    assert.equal(attr(ring, 'visibility'), i === 7 ? 'visible' : 'hidden')
  }
})
