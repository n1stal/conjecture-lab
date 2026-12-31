// Standalone Node.js diagnostics for Biniaz et al. / Foucaud-Kovse reductions.
// AHC +2 construction modifies the two left joining paths in Dong-Mao Lemma 2.2.
"use strict";
const assert = (x, m) => {
  if (!x) throw Error(m);
};
let counts = {
  cycles: 0,
  labels: 0,
  subsetChecks: 0,
  sourceGraphs: 0,
  sourceYes: 0,
  sourceNo: 0,
  sourceDFS: 0,
  blockDFS: 0,
  blockGraphs: 0,
  wholePaths: 0,
  certificatePaths: 0,
  certificateVertices: 0,
  signatureChecks: 0,
  adjacencyChecks: 0,
  segmentChecks: 0,
  zeroSignatureDeletions: 0,
};
function ahc(D) {
  assert(D >= 3 && D % 2 === 1, "odd D");
  let p = [0, 7, 1, 3, 2, 6, 4, 5];
  for (let d = 3; d < D; d += 2) {
    let n = p.length,
      adj = Array.from({ length: 4 * n }, () => []);
    const v = (i, a) => p[i] + a * n;
    const add = (a, b) => {
      adj[a].push(b);
      adj[b].push(a);
    };
    const link = (a) => {
      for (let i = 1; i < a.length; i++) add(a[i - 1], a[i]);
    };
    for (let a = 0; a < 4; a++)
      for (let i = 1; i < n - 2; i++) add(v(i, a), v(i + 1, a));
    link([v(1, 0), v(0, 0), v(1, 3)]);
    link([v(1, 1), v(0, 1), v(0, 3), v(0, 2), v(1, 2)]);
    link([v(n - 2, 3), v(n - 1, 3), v(n - 2, 1)]);
    link([v(n - 2, 2), v(n - 1, 2), v(n - 1, 0), v(n - 1, 1), v(n - 2, 0)]);
    assert(
      adj.every((x) => x.length === 2),
      "degree2",
    );
    let out = [0, 4 * n - 1];
    assert(adj[0].includes(out[1]), "extremes adjacent");
    while (out.length < 4 * n) {
      let a = out.at(-1),
        b = out.at(-2);
      out.push(adj[a].find((x) => x !== b));
    }
    assert(adj[out.at(-1)].includes(0), "closure");
    p = out;
  }
  let n = 1 << D;
  assert(p.length === n && new Set(p).size === n, "full cube");
  assert(p[0] === 0 && p[1] === n - 1, "extremes");
  for (let i = 0; i < n; i++) {
    let a = p[i],
      b = p[(i + 1) % n];
    assert(a !== b && (i & 1 ? (a & b) === b : (a & b) === a), "incl");
    counts.subsetChecks++;
  }
  counts.cycles++;
  counts.labels += n;
  return p.slice(1).concat(0);
}
function graph(n) {
  return Array.from({ length: n }, () => new Set());
}
function add(A, u, v) {
  assert(u !== v, "loop");
  A[u].add(v);
  A[v].add(u);
}
function source(m, M) {
  let A = graph(2 * m);
  for (let i = 0; i < m; i++)
    for (let j = 0; j < m; j++) if (M[i * m + j]) add(A, i, m + j);
  return A;
}
function hc(A) {
  let n = A.length,
    used = Array(n).fill(false),
    p = [0];
  used[0] = true;
  function dfs() {
    counts.sourceDFS++;
    if (p.length === n) return A[p.at(-1)].has(0);
    for (let v of A[p.at(-1)])
      if (!used[v]) {
        used[v] = true;
        p.push(v);
        if (dfs()) return true;
        p.pop();
        used[v] = false;
      }
    return false;
  }
  return dfs() ? p.slice() : null;
}
function block(A, m) {
  let b = 2 * m + 5,
    d = 3;
  while ((1 << d) - 1 < b) d += 2;
  b = (1 << d) - 1;
  let B = graph(b),
    C = Array(b).fill(false);
  for (let i = 0; i < m; i++) C[i] = true;
  C[2 * m] = true;
  for (let i = 0; i < 2 * m; i++) for (let j of A[i]) if (i < j) add(B, i, j);
  for (let j of A[0]) add(B, 2 * m, j);
  let p = 0;
  for (let i = 2 * m + 1; i < b - 2; i++) {
    C[i] = ((i - (2 * m + 1)) & 1) === 1;
    add(B, p, i);
    p = i;
  }
  let s = p;
  add(B, 2 * m, b - 2);
  add(B, b - 2, b - 1);
  C[b - 1] = true;
  assert(
    C.filter(Boolean).length === (b + 1) / 2 && C[s] && C[b - 1],
    "balance",
  );
  for (let i = 0; i < b; i++)
    for (let j of B[i]) assert(C[i] !== C[j], "bipartite");
  counts.blockGraphs++;
  return { B, C, s, t: b - 1, b, d };
}
function hp(B, s, t) {
  let n = B.length,
    used = Array(n).fill(false),
    p = [s];
  used[s] = true;
  function dfs() {
    counts.blockDFS++;
    if (p.length === n) return p.at(-1) === t;
    if (p.at(-1) === t) return false;
    for (let v of B[p.at(-1)])
      if (!used[v]) {
        used[v] = true;
        p.push(v);
        if (dfs()) return true;
        p.pop();
        used[v] = false;
      }
    return false;
  }
  return dfs() ? p.slice() : null;
}
function makeSide(q, order) {
  let { B, C, s, b, d } = q,
    m = 4 * (b + 1),
    H = graph(m),
    clique = [],
    lab = Array(m),
    paths = [];
  for (let h = 0; h < 4; h++) {
    let off = h * (b + 1);
    for (let i = 0; i < b; i++) {
      if (C[i]) clique.push(off + i);
      for (let j of B[i]) if (i < j) add(H, off + i, off + j);
    }
    clique.push(off + b);
    paths.push(order.map((i) => off + i));
  }
  for (let i = 0; i < clique.length; i++)
    for (let j = i + 1; j < clique.length; j++) add(H, clique[i], clique[j]);
  let a = ahc(d + 2);
  for (let h = 0; h < 4; h++) {
    let off = h * (b + 1);
    for (let j = 0; j < b; j++) lab[off + order[j]] = a[off + j];
    lab[off + b] = a[off + b];
  }
  assert(lab[s] === m - 1 && lab[m - 1] === 0, "portal and filler");
  let setC = new Set(clique);
  function pathFor(bit) {
    let mask = 1 << bit,
      chunks = [];
    for (let p of paths) {
      let run = [];
      for (let v of p) {
        if (lab[v] & mask) run.push(v);
        else if (run.length) {
          chunks.push(run);
          run = [];
        }
      }
      if (run.length) chunks.push(run);
    }
    for (let h = 0; h < 4; h++) {
      let x = h * (b + 1) + b;
      if (lab[x] & mask) chunks.push([x]);
    }
    for (let ch of chunks)
      assert(setC.has(ch[0]) && setC.has(ch.at(-1)), "chunk endpoints");
    let portalIndex = chunks.findIndex((ch) => ch.includes(s));
    assert(portalIndex >= 0, "portal chunk");
    let last = chunks.splice(portalIndex, 1)[0];
    assert(last[0] === s, "portal start");
    last.reverse();
    chunks.push(last);
    let p = chunks.flat();
    assert(p.at(-1) === s && p.length === m / 2, "bit path");
    return p;
  }
  let all = [];
  for (let h = 0; h < 4; h++) {
    all.push(...paths[h], h * (b + 1) + b);
  }
  return {
    H,
    lab,
    m,
    s,
    all,
    bitPaths: Array.from({ length: d + 2 }, (_, bit) => pathFor(bit)),
  };
}
function literalCheck(side, cover) {
  let { H, lab, m, s, all, bitPaths } = side,
    N = 2 * m - (cover ? 1 : 0),
    A = graph(N),
    sig = Array(N).fill(0);
  for (let i = 0; i < N; i++) {
    let sideI = i >= m ? m : 0,
      v = i - sideI;
    for (let w of H[v]) if (sideI + w < N && v < w) add(A, i, sideI + w);
  }
  add(A, s, m + s);
  const ps = [
    all,
    ...bitPaths.map((p) =>
      p.concat(
        p
          .slice()
          .reverse()
          .map((v) => m + v),
      ),
    ),
  ];
  for (let j = 0; j < ps.length; j++) {
    let p = ps[j];
    assert(p.length === m && new Set(p).size === m, "length/simple");
    for (let i = 0; i < p.length; i++) {
      assert(p[i] < N, "deleted label");
      sig[p[i]] += 1 << j;
      if (i) {
        assert(A[p[i - 1]].has(p[i]), "edge");
        counts.adjacencyChecks++;
      }
    }
    counts.certificatePaths++;
    counts.certificateVertices += p.length;
  }
  let min = cover ? 1 : 0,
    max = 2 * m - 1;
  assert(new Set(sig).size === N, "distinct");
  for (let i = 0; i < N; i++) {
    assert(sig[i] >= min && sig[i] <= max, "cover range");
    counts.signatureChecks++;
  }
  if (cover) counts.zeroSignatureDeletions++;
  counts.wholePaths++;
}
// Test all matrices on two and three vertices per shore; all literal DFS exact.
function test(m, M) {
  let A = source(m, M),
    cy = hc(A),
    q = block(A, m),
    p = hp(q.B, q.s, q.t);
  counts.sourceGraphs++;
  assert(!!cy === !!p, "source/block equivalence");
  if (p) {
    counts.sourceYes++;
    let side = makeSide(q, p);
    literalCheck(side, false);
    literalCheck(side, true);
  } else counts.sourceNo++;
}
for (let m = 2; m <= 3; m++)
  for (let v = 0; v < 1 << (m * m); v++)
    test(
      m,
      Array.from({ length: m * m }, (_, i) => (v >> i) & 1),
    );
// Independent random and planted cycles at sizes 4..6 (bounded DFS).
let seed = 20261231;
function rnd(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
}
for (let m = 4; m <= 6; m++)
  for (let z = 0; z < 80; z++) {
    let M = Array.from({ length: m * m }, () => (rnd(100) < 30 ? 1 : 0));
    if (z % 2 === 0)
      for (let i = 0; i < m; i++) {
        M[i * m + i] = 1;
        M[((i + 1) % m) * m + i] = 1;
      }
    test(m, M);
  }
// AHC all odd dimensions to 13, including unused larger controls.
for (let d = 3; d <= 13; d += 2) ahc(d);
// Literal combinatorial identity for all finite binary strings with no consecutive I.
// For path pieces C endpoints, each has C-I = 1 + count(C-C).
for (let l = 1; l <= 15; l++)
  for (let z = 0; z < 1 << l; z++) {
    if ((z & 1) !== 0 || ((z >> (l - 1)) & 1) !== 0 || (z & (z >> 1)) !== 0)
      continue;
    let I = 0,
      cc = 0;
    for (let i = 0; i < l; i++) {
      I += (z >> i) & 1;
      if (i && ((z >> (i - 1)) & 3) === 0) cc++;
    }
    assert(l - 2 * I === 1 + cc, "segment identity");
    counts.segmentChecks++;
  }
console.log(JSON.stringify(counts));
