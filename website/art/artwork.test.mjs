import { test } from 'node:test'
import assert from 'node:assert/strict'
import { bell, network, rosette } from './artwork.mjs'
import { bellTests, flood } from '../figures/models.mjs'

const noop = () => {}
const parts = { grid:noop, sphere:noop, arc:noop, rod:noop, bearing:noop }
const tau = 2 * Math.PI

test('The 42 Bell wires join the correct settings and mark equality in gold', () => {
  const tests = []
  function station([x, , z]) {
    return (10 + Math.round(10*Math.atan2(z,x)/tau)) % 10
  }
  bell({ sweep(i, path, width, metal) {
    tests.push({ i:station(path(0)), j:station(path(1)), equal:metal===1 })
  } }, parts)
  assert.deepEqual(tests,bellTests.map(({ i, j, equal }) => ({ i, j, equal })))
})

test('All 24 network vertices and every pulse match the interactive figure', () => {
  const centers = [], actual = [[],[],[],[]]
  const { edges, rounds } = flood(4)
  // The sculpture puts path vertices before apexes. The figure groups six
  // vertices per block, numbering each apex last within its own block.
  function node(p) {
    const k=centers.findIndex(q=>Math.hypot(...q.map((v,j)=>v-p[j]))<1e-8)
    assert.ok(k>=0)
    return k>=20 ? 6*(k-20)+5 : 6*Math.floor(k/5)+k%5
  }
  const lines=[]
  network({ sweep(i,path,width,metal,signal=0) {
    if(!signal) return
    const a=node(path(0)), b=node(path(1))
    lines.push([a,b].sort((x,y)=>x-y).join('-'))
    for(let r=0;r<4;r++) {
      const flags=(signal-3)>>(r*2)
      if(flags&1) actual[r].push(a+'→'+b)
      if(flags&2) actual[r].push(b+'→'+a)
    }
  } }, { ...parts,bearing(p){centers.push(p)} })
  assert.equal(centers.length,24)
  assert.deepEqual(lines.sort(),edges.map(([a,b])=>[a,b].sort((x,y)=>x-y).join('-')).sort())
  assert.deepEqual(actual.map(r=>r.sort()),rounds.map(r=>r.map(pair=>pair.join('→')).sort()))
})

test('All ten roots have four closed contours of constant height and level', () => {
  const levels = []
  rosette({ sweep(i, path) {
    if(i>=40) return // two calibration rings
    const height=path(0)[2]
    function level([x,y]) {
      const r=(Math.hypot(x,y)/.813)**10
      const a=10*Math.atan2(y,x)
      return Math.hypot(r*Math.cos(a)-1,r*Math.sin(a))
    }
    const t=level(path(0))
    assert.ok(t>0 && t<1)
    levels.push(t)
    for(let j=0;j<=360;j++) {
      const p=path(j/360)
      assert.ok(Math.abs(level(p)-t)<1e-10)
      assert.equal(p[2],height)
    }
    assert.ok(Math.hypot(...path(0).map((v,j)=>v-path(1)[j]))<1e-10)
  } }, parts)
  assert.equal(levels.length,40)
  assert.equal(new Set(levels.map(t=>t.toFixed(7))).size,4)
})
