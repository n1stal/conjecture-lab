import { test } from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import sharp from 'sharp'
import { depths, levelAt, inspectionFrame, printPath } from './sections.mjs'
import { observations } from '../lib/observations.mjs'
import { bellTests, flood } from '../figures/models.mjs'
import { rosette } from './artwork.mjs'

test('each cut passes through the inner tip in the readout and stays on its stated level', () => {
  const tips=[]
  rosette({sweep(i,path) {
    if(i>3) return
    const [x,y,z] = path(.5)
    assert(Math.abs(y)<1e-10)
    const v=depths[i]
    const t=levelAt(v)
    assert(Math.abs(z-(.106-.312*v))<1e-10)
    const r=x/.813
    assert(Math.abs(1-r**10-t)<1e-10)
    const text=observations[3].choices[i+1]
    assert(text[1].endsWith(t.toFixed(5)))
    assert(text[2].includes(r.toFixed(3)))
    assert.equal(inspectionFrame(3,i+1).study[2],v)
    tips.push(r)
  }},{sphere(){},grid(){},rod(){}})
  assert.equal(tips.length,4)
  assert.deepEqual(tips,[...tips].sort((a,b)=>b-a))
})

test('the 3D experiments count directed messages and distinguish a failed test from an equality rule', () => {
  const counts=flood(4).rounds.map(messages=>messages.length)
  assert.deepEqual(counts,[12,24,26,0])
  assert.deepEqual(observations[2].choices.slice(1).map(([,s])=>parseInt(s)),counts)
  const miss=observations[1].miss
  const indices = key => bellTests.flatMap((t,i)=>t[key]!==Number(t.equal)?[i]:[])
  assert.deepEqual(indices('local'),[miss])
  assert.deepEqual(indices('quantum'),[])
  assert.equal(bellTests[miss].equal,true)
  assert.match(observations[1].choices[1][1],/^41 of 42/)
  assert.match(observations[1].choices[2][1],/^42 of 42/)
})

test('every study setting has a different nonempty fallback rendered from the model', async () => {
  const distinct = new Set()
  for (const [shape,exercise] of observations.entries()) {
    for (const i of exercise.choices.keys()) {
      const buf=readFileSync(new URL('../public'+printPath(shape,i),import.meta.url))
      assert(buf.byteLength<400000)
      assert(!distinct.has(buf.toString('base64')))
      distinct.add(buf.toString('base64'))
      const info=await sharp(buf).metadata()
      assert.equal(info.format,'webp')
      assert.equal(info.width,info.height)
      assert(info.width>=1024)
    }
  }
})
