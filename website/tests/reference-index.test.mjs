import { test } from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { loadCorpus } from '../lib/corpus.mjs'
import { escape as esc } from '../lib/html.mjs'

const corpus = loadCorpus()
const { groups, workCount, papers } = corpus.citationIndex
const sources = groups.flatMap(g => g.records)
const file = name => readFileSync(new URL('../' + name, import.meta.url), 'utf8')

test('each citing work appears once across releases, editions and notebook references', () => {
  const overview = JSON.parse(file('dist/citations.json'))
  const direct = overview.groups.filter(g => ['papers', 'manuscripts'].includes(g.id)).flatMap(g => g.records)
  assert.equal(papers.length, direct.length)
  assert.equal(workCount, new Set(direct.flatMap(s => s.works.map(w => w.url))).size)
  assert.equal(new Set(papers.map(s => s.title)).size, papers.length)
  const frankl = corpus.notebooks.find(n => n.id === 'notebook-frankl-union-closed')
  assert.equal(frankl.received.filter(s => s.id === 'P04').length, 1)
  assert.equal(papers.find(s => s.id === 'P04').references.length, 2)
  assert.deepEqual(corpus.entries.filter(e => e.received.some(r => r.id === 'E06')).map(e => e.id).sort(),
    ['van-cott-zhang-521', 'van-cott-zhang-seven'])
})

test('links preserve historical credits and separate citations from other coverage', () => {
  const seeds = JSON.parse(file('../docs/catalogue-seeds.json'))
  const html = file('dist/catalogue/citations/index.html')
  for (const entry of corpus.entries) {
    for (const original of seeds.received_citations[entry.id] ?? []) {
      assert.deepEqual(entry.citations.find(c => c.url === original.url), original)
    }
    const direct = entry.received.filter(s => ['paper', 'manuscript', 'encyclopedia'].includes(s.type))
    assert.deepEqual(new Set(entry.citations.map(c => c.url)), new Set(direct.map(s => s.url)), entry.id)
    assert(!entry.received.some(s => s.group === 'other'))
  }
  for (const record of sources) {
    assert(html.includes('id="' + record.id + '"'), record.id)
    for (const { url } of [record, ...record.links]) assert(html.includes('href="' + esc(url) + '"'), url)
  }
})
