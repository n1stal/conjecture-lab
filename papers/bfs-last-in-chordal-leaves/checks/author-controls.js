function search(A, t, root) {
  let n = A.length,
    all = (1 << n) - 1,
    path = [root],
    who = Array(n).fill(-1),
    first = Array(n).fill(n),
    last = Array(n).fill(-1);
  who[root] = 0;
  for (let j = 0; j < n; j++) if ((A[root] >> j) & 1) first[j] = last[j] = 0;
  let nodes = 0;
  function rec(S) {
    nodes++;
    if (S === all) return path.slice();
    let mn = n;
    for (let j = 0; j < n; j++)
      if (!((S >> j) & 1)) mn = Math.min(mn, first[j]);
    if (mn === n) return null;
    for (let v = 0; v < n; v++)
      if (!((S >> v) & 1) && first[v] === mn && path[last[v]] !== t) {
        let oldF = first.slice(),
          oldL = last.slice(),
          k = path.length;
        path.push(v);
        for (let j = 0; j < n; j++)
          if (!((S >> j) & 1) && (A[v] >> j) & 1) {
            first[j] = Math.min(first[j], k);
            last[j] = k;
          }
        let r = rec(S | (1 << v));
        if (r) return r;
        path.pop();
        first = oldF;
        last = oldL;
      }
    return null;
  }
  return rec(1 << root);
}
function chordal(A) {
  let n = A.length,
    S = (1 << n) - 1;
  while (S) {
    let hit = false;
    for (let v = 0; v < n; v++)
      if ((S >> v) & 1) {
        let N = A[v] & S,
          ok = true;
        for (let j = 0; j < n; j++)
          if ((N >> j) & 1)
            if ((N & ~(1 << j) & ~A[j]) !== 0) {
              ok = false;
              break;
            }
        if (ok) {
          S ^= 1 << v;
          hit = true;
          break;
        }
      }
    if (!hit) return false;
  }
  return true;
}
function connected(A) {
  let S = 1;
  while (1) {
    let z = S;
    for (let j = 0; j < A.length; j++) if ((S >> j) & 1) z |= A[j];
    if (S === z) return S === (1 << A.length) - 1;
    S = z;
  }
}

function local(A, t, r) {
  let n = A.length,
    all = (1 << n) - 1,
    L = A[r],
    L2 = 0;
  for (let i = 0; i < n; i++) if ((L >> i) & 1) L2 |= A[i];
  L2 &= ~(L | (1 << r));
  let rest = L & ~(1 << t),
    S = rest & ~A[t];
  for (;;) {
    let x = S;
    for (let j = 0; j < n; j++) if ((S >> j) & 1) x |= A[j] & rest;
    if (x === S) break;
    S = x;
  }
  let F = rest & ~S,
    bad = L2 & A[t];
  for (let j = 0; j < n; j++) if ((S >> j) & 1) bad &= ~A[j];
  let done = 0;
  function group(p) {
    let D = A[p] & L2 & ~done,
      Z = D & ~bad;
    for (let j = 0; j < n; j++) if ((done >> j) & 1) Z |= A[j] & D;
    for (;;) {
      let x = Z;
      for (let j = 0; j < n; j++) if ((Z >> j) & 1) x |= A[j] & D;
      if (x === Z) break;
      Z = x;
    }
    return Z === D ? D : -1;
  }
  while (F) {
    let p = -1;
    for (let j = 0; j < n; j++)
      if ((F >> j) & 1 && group(j) >= 0) {
        p = j;
        break;
      }
    if (p < 0) return false;
    done |= group(p);
    F ^= 1 << p;
  }
  return group(t) >= 0;
}
let checks = 0,
  localchecks = 0,
  bad = null;
function chk(A) {
  let n = A.length;
  for (let t = 0; t < n; t++) {
    let yes = false,
      other = false;
    for (let r = 0; r < n; r++)
      if ((A[t] >> r) & 1) {
        let a = local(A, t, r),
          b = !!search(A, t, r);
        localchecks++;
        if (a !== b) {
          bad = { A, t, r, a, b };
          return false;
        }
        yes |= a;
      }
    if (!yes)
      for (let r = 0; r < n; r++)
        if (r !== t && !((A[t] >> r) & 1) && search(A, t, r)) {
          bad = { A, t, r, far: true };
          return false;
        }
    checks++;
  }
  return true;
}
outer: for (let n = 2; n <= 6; n++) {
  let es = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) es.push([i, j]);
  for (let m = 0; m < 1 << es.length; m++) {
    let A = Array(n).fill(0);
    for (let i = 0; i < es.length; i++)
      if ((m >> i) & 1) {
        let [u, v] = es[i];
        A[u] |= 1 << v;
        A[v] |= 1 << u;
      }
    if (!connected(A) || !chordal(A)) continue;
    if (!chk(A)) break outer;
  }
}
let seed = 1234;
function rnd(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
}
if (!bad)
  for (let it = 0; it < 2500; it++) {
    let n = 7 + rnd(3),
      A = Array(n).fill(0);
    for (let v = 1; v < n; v++) {
      let cl = [rnd(v)];
      for (let j = 0; j < v; j++)
        if (!cl.includes(j) && cl.every((k) => (A[j] >> k) & 1) && rnd(3))
          cl.push(j);
      for (let j of cl) {
        A[v] |= 1 << j;
        A[j] |= 1 << v;
      }
    }
    if (!chk(A)) break;
  }
console.log({ checks, localchecks, bad });

if (bad !== null) throw Error("BFS counterexample " + JSON.stringify(bad));
