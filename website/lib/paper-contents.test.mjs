import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { test } from 'node:test'
import contents from '../data/paper-contents.json' with { type: 'json' }
import { paperContents } from './paper-contents.mjs'

const bytes = Buffer.from('one edition')
const sha256 = createHash('sha256').update(bytes).digest('hex')
const first = { title: 'The L² case', page: 1 }
const second = { title: 'For k ≥ 64', page: 1 }
const last = { title: 'References', page: 4 }
const sample = { sha256, pages: 4, sections: [first, second, last] }
const lookup = record => paperContents('example', bytes, { example: record })

test('preserves same-page destinations, math, and the final physical page', () => {
  assert.deepEqual(lookup(sample), sample)
  const unbookmarked = { sha256, pages: 1, sections: [] }
  assert.deepEqual(lookup(unbookmarked), unbookmarked)
})

test('an absent entry or revised manuscript cannot inherit the old page count or links', () => {
  const index = { example: sample }
  assert.equal(paperContents('missing', bytes, index), null)
  assert.equal(paperContents('toString', bytes, index), null)
  assert.equal(paperContents('example', undefined, index), null)
  assert.equal(paperContents('example', Buffer.from('new edition'), index), null)
  assert.equal(paperContents('example', bytes.subarray(1), index), null)
  assert.deepEqual(paperContents('example', new Uint8Array(bytes), index), sample)
})

test('rejects invalid counts, page drift, unresolvable labels and malformed records', () => {
  for (const record of [null, {}, { ...sample, sections: null }, { ...sample, sha256: null }]) {
    assert.equal(lookup(record), null)
  }
  for (const pages of [0, -1, 1.1, '4', 2 ** 53]) assert.equal(lookup({ ...sample, pages }), null)
  for (const page of [0, -1, 1.1, '1', 5]) {
    assert.equal(lookup({ ...sample, sections: [{ ...first, page }] }), null)
  }
  for (const title of [null, '', '  ', 'tex \\ref{t}', 'unknown ??', 'bad\uFFFD', 'bad\nline', 'bad\u200B', '$x$', 'qquad']) {
    assert.equal(lookup({ ...sample, sections: [{ ...first, title }] }), null)
  }
  for (const sections of [[null], [first, last, second]]) assert.equal(lookup({ ...sample, sections }), null)
})

test('the checked index is structurally valid independently of later manuscript edits', () => {
  for (const [id, record] of Object.entries(contents)) {
    assert.match(id, /^[a-z0-9]+(?:-[a-z0-9]+)*$/)
    assert.match(record.sha256, /^[0-9a-f]{64}$/)
    // Supply matching test bytes without requiring an older PDF in the checkout.
    assert.ok(lookup({ ...record, sha256 }), id)
  }
})
