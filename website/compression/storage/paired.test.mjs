import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { makeRings, project, view } from './drawing.mjs'
import { pairedStudy } from './index.mjs'
import { original, limit, onePercent, remaining, files, saving, rows, stages } from './measure.mjs'
import receipts from '../../../research/brainfreeze-weight-repacking/receipts/paired.json' with {type:'json'}
import prefix from '../../../research/brainfreeze-weight-repacking/receipts/prefix.json' with {type:'json'}
import records from '../../../research/brainfreeze-weight-repacking/receipts/records.json' with {type:'json'}

const kit = new URL('../../../research/brainfreeze-weight-repacking/',import.meta.url)

test('the public inventory and source files match the kit manifest',()=>{
  const text=readFileSync(new URL('SOURCES.sha256',kit),'utf8').trimEnd().split('\n')
  const seen=new Set()
  for (const row of text) {
    const [,hash,file]=/^([0-9a-f]{64})  (\.\/[\w./-]+)$/.exec(row)
    assert(!file.includes('..') && !seen.has(file))
    seen.add(file)
    const bytes=readFileSync(new URL(file,kit))
    assert.equal(createHash('sha256').update(bytes).digest('hex'),hash,file)
  }
  for(const name of ['README.md','NOTICE.md','independent/AUDIT.md','independent/check.py',
    'receipts/records.json','receipts/paired.json','receipts/prefix.json','inventory.py','verify.py'])
    assert(seen.has('./'+name),name)
})

test('the fresh packet prefix and the supplied archive are distinct checks',()=>{
  assert.equal(prefix.completed,false)
  assert.equal(prefix.full_recovery_verified,false)
  assert.equal(prefix.input_sha256.comp9,receipts.local_compressor.sha256)
  assert.equal(prefix.input_sha256.enwik9,'159b85351e5f76e60cbe32e04c677847a9ecba3adc79addab6f4c6c7aa3744bc')
  const check=prefix.after_shutdown
  assert.equal(check.bytes,2097152)
  assert(check.includes_header && check.separate_file_compared)
  assert.equal(check.reference_packet_offset,receipts.release_archive.bytes-receipts.payload.bytes-8)
  assert(prefix.in_run_checks.every(([n,digest])=>n<check.bytes && /^[a-f0-9]{64}$/.test(digest)))
  assert.equal(prefix.in_run_checks.length,9)
  assert(pairedStudy('a'.repeat(40)).body.includes(check.bytes.toLocaleString('en-US')))
})

test('the two matching loader inventories include generated arrays and descriptors',()=>{
  const widths={int8:1,bfloat16:2,float32:4,int32:4}
  assert.equal(records.length,597)
  let descriptors=0,payload=0,generated=0,last=-1
  const names=new Set()
  for(const [slot,key,kind,dims,n,digest] of records) {
    assert(slot>last && slot<76*17 && !names.has(key))
    last=slot
    names.add(key)
    assert.equal(widths[kind]*dims.reduce((s,n)=>s*n,1),n,key)
    assert.match(digest,/^[0-9a-f]{64}$/)
    descriptors+=6+4*dims.length
    payload+=n
    if(key==='rope.sin'||key==='rope.cos')generated+=n
  }
  assert.equal(generated,33554432)
  assert.equal(descriptors,6794)
  assert.equal(payload,43051922)
  assert.equal(payload+descriptors,43058716)
})

test('all four changes reconcile to the independently measured file sizes',()=>{
  assert.equal(receipts.qualifying_score,false)
  assert.equal(receipts.new_full_encode,false)
  assert.equal(receipts.new_full_decode,false)
  for(const [prefix,key] of [['release',1],['local',2]]) {
    const parts=receipts[prefix+'_parts']
    const program=Object.values(parts).reduce((s,v)=>s+v.bytes,0)
    const archive=receipts[prefix+'_decoder'].bytes+parts.model.bytes+receipts.payload.bytes+8
    assert.deepEqual(files.map(r=>r[key]),[program,archive,0,program+archive])
  }
  assert.deepEqual(rows.map(r=>r.bytes),[58202,58202,-5714,-5744])
  assert.deepEqual(stages.map(s=>s.delta),[0,58202,116404,110690,104946])
  assert.equal(stages.at(-1).total,files.at(-1)[2])
  assert.equal(original,92377889)
  assert.equal(limit,91454110)
  assert.equal(onePercent,saving+remaining)
  assert.equal(remaining,818833)
  const {body}=pairedStudy('a'.repeat(40))
  assert(body.includes('818,833 bytes short') && body.includes('Storage test only'))
  assert(body.includes('/blob/'+'a'.repeat(40)+'/research/brainfreeze-weight-repacking/'))
})

test('each ring carries one complete ordered set of transverse sections',()=>{
  const rings=makeRings()
  for (const ring of [0,1]) {
    const set=rings.filter(x=>x.ring===ring)
    assert.deepEqual(set.map(x=>x.index),records.map((_,i)=>i))
  }
  for (const pose of [view,[0,0,0],[1,.5,-.4],[-3,1.98,.14]]) {
    project(rings,pose)
    assert(rings.every((s,i)=>!i||s.depth>=rings[i-1].depth))
    assert(rings.every(s=>s.points.every(x=>Number.isFinite(x) && x>0 && x<1)))
  }
})
