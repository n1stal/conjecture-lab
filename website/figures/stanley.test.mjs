import assert from 'node:assert/strict'
import test from 'node:test'
import { parseFragment } from 'parse5'
import { centered, shifts, stanley, twosAndThrees } from './stanley.mjs'

// Two independent checks. Multiply the factors of the Gaussian polynomial
// as truncated integer series. Separately walk every possible boundary path
// by choosing which steps point down. Production enumerates decreasing rows.
function polynomial(k, width) {
  const size = k * width
  const p = Array(size+1).fill(0)
  p[0] = 1
  for (let j = 1; j <= k; j++) {
    for (let i = size; i >= width+j; i--) p[i] -= p[i-width-j]
    for (let i = j; i <= size; i++) p[i] += p[i-j]
  }
  return p
}

function pathShapes(k, width) {
  const shapes = Array.from({ length:k*width+1 }, () => [])
  for (let mask = 0; mask < 2**(k+width); mask++) {
    if (mask.toString(2).replaceAll('0','').length !== k) continue
    let x = width
    const parts = []
    for (let j = 0; j < k+width; j++) {
      if (mask & (1<<j)) parts.push(x)
      else x--
    }
    const n = parts.reduce((a,b) => a+b, 0)
    shapes[n].push(parts.filter(Boolean).join(' '))
  }
  for (const list of shapes) list.sort()
  return shapes
}

function comparePaths(list, expected) {
  assert.deepEqual(list.map(parts => parts.join(' ')).sort(), expected)
}

const pairs = []
for (const A of [4,5,6,7]) {
  const m = A + 5
  for (let b = 3; 3*b <= 5*m-16; b++) {
    if ((5*m-5*b)%2) continue
    pairs.push({ A, B:b-3, s:5*(m-b)/2 + b - 8 })
  }
}

test('the legal shifts follow the source inequalities in m and b', () => {
  for (const A of [4,5,6,7]) {
    const allowed = pairs.filter(p => p.A === A).reverse().map(p => p.s)
    assert.deepEqual(shifts(A),allowed)
    for (let s = -1; s <= 18; s++) {
      if (!allowed.includes(s)) assert.throws(() => centered(A,s), RangeError)
    }
  }
  assert.equal(pairs.length,20)
  assert.throws(() => centered(3,0),RangeError)
  assert.throws(() => centered(4,2.5),RangeError)
})

test('all centered coefficients and every available Young diagram agree with both models', () => {
  let inspected = 0, drawings = 0, pairings = 0
  for (const {A,B,s} of pairs) {
    const {N,B:width,columns,drops,focus} = centered(A,s)
    assert.equal(N,5*A)
    assert.equal(width,B)
    assert.equal(3*B+2*s,N)
    assert.equal(columns.length,N+1)
    const p = polynomial(5,A), q = polynomial(3,B)
    const left = pathShapes(5,A), right = pathShapes(3,B)
    const D = p.map((v,n) => v - (q[n-s] ?? 0))
    assert.ok(D.every(x => x >= 0))
    assert.deepEqual(D,D.slice().reverse())
    const beforeCenter = []
    for (let n = 1; 2*n <= N; n++) if (D[n] < D[n-1]) beforeCenter.push(n)
    assert.deepEqual(drops,beforeCenter)
    assert.ok(Number.isInteger(focus) && focus >= 0 && focus <= N)
    if (drops.length) assert.ok(drops.includes(focus))
    for (let i = 0; i <= N; i++) {
      const {n,a,b,d} = columns[i]
      assert.deepEqual([n,a.length,b.length,d],[i,p[i],q[i-s] ?? 0,D[i]])
      comparePaths(a,left[n])
      comparePaths(b,right[n-s] ?? [])
      inspected++
      drawings += a.length + b.length
      pairings += a.length * Math.max(b.length,1)
    }
  }
  assert.deepEqual([inspected,drawings,pairings],[590,10731,50242])
})

function restricted(top, n) {
  if (n < 0) return 0
  const ways = Array(n+1).fill(0)
  ways[0] = 1
  for (let t = 2; t <= top; t++) {
    for (let j = t; j <= n; j++) ways[j] += ways[j-t]
  }
  return ways[n]
}

test('the first-difference argument stops at the stated width', () => {
  for (const {A,s} of pairs) {
    const terms = twosAndThrees(s)
    if (s === 1) assert.equal(terms,null)
    else {
      assert.ok(terms.every(x => x===2 || x===3))
      assert.equal(terms.reduce((x,y) => x+y,0),s)
    }
    const {columns} = centered(A,s)
    const delta = k => columns[k].d - (columns[k-1]?.d ?? 0)
    for (let n = 0; n <= A; n++) {
      assert.equal(delta(n),restricted(5,n)-restricted(3,n-s))
      assert.equal(delta(n)<0,s===1 && n===1)
    }
  }
  const three = (A,s,i) => centered(A,s).columns.slice(i,i+3).map(c => c.d)
  for (const A of [4,7]) assert.deepEqual(three(A,1,0),[1,0,1])
  assert.deepEqual(three(4,7,8),[10,9,10])
  assert.deepEqual(three(7,7,8),[16,19,23])
  assert.deepEqual(centered(4,4).drops,[])
  assert.deepEqual(centered(6,0).drops,[])
  assert.deepEqual(centered(6,15).drops,[15])
  assert.deepEqual(centered(4,10).columns[10].b,[[]])
  assert.deepEqual(centered(4,10).columns[9].b,[])
})

test('the scriptless figure distinguishes an empty path from a missing term', () => {
  const html = stanley.workspace()
  const errors = []
  parseFragment(stanley.plate()+html, {onParseError:e=>errors.push(e)})
  assert.deepEqual(errors,[])
  assert.doesNotMatch(html,/undefined|NaN|Infinity|<script/)
  assert.match(stanley.plate(),/viewBox="0 0 600 400"/)
  assert.match(html,/data-sz-parts="1"/)
  assert.match(html,/data-sz-parts=""/)
  assert.match(html,/Empty shape/)
  assert.match(html,/1, 0, 1/)
  assert.match(html,/10, 9, 10/)
  assert.match(html,/aria-live="polite"/)
  assert.equal(html.match(/<fieldset[^>]* disabled/g).length,2)
  assert.equal(html.match(/<tr/g).length,22)
  assert.equal(html.match(/data-sz-drop=/g).length,3)
  assert.match(stanley.foot,/sufficiently large/)
  assert.match(stanley.foot,/k ≥ 5/)
})
