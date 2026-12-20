import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { readingNotes, proofNotes, guideIndex, readingRoom } from './guide.mjs'
import proofs from '../data/proof-notes.json' with { type: 'json' }
import { loadCorpus } from './corpus.mjs'
import { paperContents } from './paper-contents.mjs'
import all from '../data/reading-notes.json' with { type: 'json' }

function publication(id) {
  const links={ pdf: '/papers/'+id+'/paper.pdf' }
  const bytes=readFileSync(new URL('../..'+links.pdf,import.meta.url))
  const contents=paperContents(id,bytes)
  return { id,links,contents,notes:readingNotes(id,contents) }
}

test('the paper guide addresses physical pages and source lines from a single edition', t=>{
  let groups=0, lines=0, located=0
  for (const id of Object.keys(all)) {
    const paper=publication(id)
    assert(paper.contents,id)
    assert(paper.notes?.length>=2,id)
    for (const note of paper.notes) {
      groups++
      if (note.page) {
        located++
        assert(note.spots.length)
      }
      for (const { href,spots } of note.citations) {
        assert.match(href,/^https:\/\/github\.com\/n1stal\/conjecture-lab\/blob\/[a-f0-9]{40}\/.+#L\d+(-L\d+)?$/)
        for (const [page,top,bottom] of spots) {
          assert(page>=1 && page<=paper.contents.pages,id)
          assert(top>=0 && bottom<=1000 && bottom>top,id)
        }
        lines++
      }
    }
    const markup=guideIndex(paper)
    assert.equal((markup.match(/data-passage=/g)??[]).length,paper.notes.filter(note=>note.page).length)
  }
  t.diagnostic(`${groups} topics, ${located} with paper locations, ${lines} line references`)
})

test('a proof guide opens pinned lines with the matching formal revision', t=>{
  const byId=new Map(loadCorpus().entries.map(e=>[e.id,e]))
  let groups=0, lines=0
  for (const id of Object.keys(proofs)) {
    const entry=byId.get(id)
    assert.equal(entry.track,'catalogue')
    assert(!entry.links.pdf)
    const notes=proofNotes(entry)
    assert(notes?.length>=2,id)
    assert.equal(proofNotes({...entry,commit:'0'.repeat(40)}),null)
    assert.equal(readingRoom({...entry,notes}),'')
    const markup=guideIndex({...entry,notes})
    for (const note of notes) {
      groups++
      assert(!note.page)
      assert(markup.includes(note.citations[0].href))
      for (const {href} of note.citations) {
        assert.match(href,/#L\d+(-L\d+)?$/)
        if (!href.includes('/catalogue/')) assert(href.includes('/blob/'+entry.commit+'/'),href)
        lines++
      }
    }
  }
  t.diagnostic(`${groups} topics with ${lines} pinned proof references`)
})

test('links to another edition disappear and invalid line numbers and paths fail the build',()=>{
  const id='outcome-equality-bell-facet'
  const {contents}=publication(id)
  assert.equal(readingNotes(id,null),null)
  assert.equal(readingNotes(id,{...contents,sha256:'0'.repeat(64)}),null)
  const altered=structuredClone(all[id])
  const file=altered.files[0]
  const ref=altered.notes[0].sources[0]
  for (const [arr,slot,invalid] of [[file,0,'papers/../../x'],[file,1,'main'],[ref,1,0],[ref,2,1.1],
    [ref,0,500],[ref[3][0],0,contents.pages+1],[ref[3][0],2,0]]) {
    const previous=arr[slot]
    arr[slot]=invalid
    assert.throws(()=>readingNotes(id,contents,{[id]:altered}),/Invalid reading guide/)
    arr[slot]=previous
  }
  assert.equal(readingNotes(id,contents)[2].page,3)
})
