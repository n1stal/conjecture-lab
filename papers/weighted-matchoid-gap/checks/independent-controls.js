// Independent audit controls: P3 palette integer membership counts,
// graphic matroid tight-chain minors, and exact rational parameter bounds.
let C = {
  palettes: 0,
  demands: 0,
  middleTests: 0,
  graphicCases: 0,
  tightSets: 0,
  minorChecks: 0,
  independenceChecks: 0,
  contractionChecks: 0,
  constantCases: 0,
};
function assert(x, m) {
  if (!x) throw Error(m);
}
function testPalette(c, n) {
  C.palettes++;
  let A = c.reduce((s, x, i) => s + (i & 1 ? x : 0), 0),
    B = c.reduce((s, x, i) => s + (i & 2 ? x : 0), 0),
    M = c.slice(4).reduce((s, x) => s + x, 0);
  for (let d = 1; d <= Math.floor(M / 2); d++) {
    if (2 * A < 3 * d || 2 * B < 3 * d) continue;
    C.demands++;
    let yes = false;
    for (let t0 = 0; t0 <= c[4] && !yes; t0++)
      for (let t1 = 0; t1 <= c[5] && !yes; t1++)
        for (let t2 = 0; t2 <= c[6] && !yes; t2++) {
          let t3 = d - t0 - t1 - t2;
          if (t3 < 0 || t3 > c[7]) continue;
          C.middleTests++;
          if (A - t1 - t3 >= d && B - t2 - t3 >= d) yes = true;
        }
    assert(yes, "palette P3");
  }
}
let c = Array(8).fill(0);
for (let n = 0; n <= 14; n++) {
  function gen(i, left) {
    if (i === 7) {
      c[7] = left;
      testPalette(c, n);
      return;
    }
    for (let x = 0; x <= left; x++) {
      c[i] = x;
      gen(i + 1, left - x);
    }
  }
  gen(0, n);
}
let seed = 334499;
function rnd(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return Math.floor((seed / 2 ** 32) * n);
}
function pop(s) {
  let k = 0;
  while (s) {
    s &= s - 1;
    k++;
  }
  return k;
}
// Cycle through every size pair. Sample only the edges and other data.
const sizes = new Set();
for (let trial = 0; trial < 800; trial++) {
  let nv = 2 + (trial % 6),
    ne = 2 + (Math.floor(trial / 6) % 8),
    edges = Array.from({ length: ne }, () => [rnd(nv), rnd(nv)]),
    N = 1 << ne;
  let rk = Array(N).fill(0);
  for (let S = 0; S < N; S++) {
    let p = Array.from({ length: nv }, (_, i) => i),
      find = (i) => {
        while (p[i] !== i) i = p[i];
        return i;
      };
    for (let e = 0; e < ne; e++)
      if (S & (1 << e)) {
        let u = find(edges[e][0]),
          v = find(edges[e][1]);
        if (u !== v) {
          p[u] = v;
          rk[S]++;
        }
      }
  }
  let ind = Array.from({ length: N }, (_, i) => i).filter(
    (s) => rk[s] === pop(s),
  );
  let den = 2 + rnd(6),
    x = Array(ne).fill(0);
  for (let d = 0; d < den; d++) {
    let s = ind[rnd(ind.length)];
    for (let i = 0; i < ne; i++) if (s & (1 << i)) x[i]++;
  }
  let supp = x.reduce((s, z, i) => s | (z ? 1 << i : 0), 0);
  if (!supp) continue;
  C.graphicCases++;
  sizes.add(10 * nv + ne);
  let X = Array(N).fill(0);
  for (let S = 1; S < N; S++) {
    let b = S & -S,
      i = 31 - Math.clz32(b);
    X[S] = X[S ^ b] + x[i];
  }
  let tight = [];
  for (let S = supp; ; S = (S - 1) & supp) {
    assert(X[S] <= den * rk[S], "feasible average");
    if (X[S] === den * rk[S]) tight.push(S);
    if (!S) break;
  }
  let U = tight.reduce((s, t) => s | t, 0),
    chain = [0];
  while (chain.at(-1) !== U) {
    let s = chain.at(-1),
      t = tight
        .filter((t) => t !== s && (t & s) === s)
        .sort((a, b) => pop(a) - pop(b))[0];
    assert(t !== undefined, "chain");
    chain.push(t);
  }
  let blocks = [];
  for (let j = 1; j < chain.length; j++)
    blocks.push([chain[j - 1], chain[j] ^ chain[j - 1]]);
  if (U !== supp) blocks.push([U, supp ^ U]);
  for (let t of tight) {
    C.tightSets++;
    for (let j = 1; j < chain.length; j++) {
      let b = chain[j] ^ chain[j - 1];
      assert((t & b) === 0 || (t & b) === b, "tight union");
    }
  }
  for (let [prefix, B] of blocks)
    for (let s = B; ; s = (s - 1) & B) {
      C.minorChecks++;
      assert(
        X[s] <= den * (rk[prefix | s] - rk[prefix]),
        "minor x feasibility",
      );
      if (!s) break;
    }
  for (let s = supp; ; s = (s - 1) & supp) {
    C.independenceChecks++;
    if (blocks.every(([a, b]) => rk[a | (s & b)] - rk[a] === pop(s & b)))
      assert(rk[s] === pop(s), "refined independent implies old");
    if (!s) break;
  }
  for (let i = 0; i < ne; i++)
    if (x[i] === den) {
      let b = 1 << i,
        R = supp ^ b;
      for (let s = R; ; s = (s - 1) & R) {
        C.contractionChecks++;
        assert(X[s] <= den * (rk[s | b] - rk[b]), "x=1 contraction");
        if (!s) break;
      }
    }
}
function exact(p) {
  let m = 1000000n * p ** 10n,
    h = 100n * p ** 3n,
    Delta = p * (p - 1n);
  // common denominator 2p*m*h for d,alpha,eta; verify source inequalities directly
  let scale = 2n * p * m * h,
    d = scale / p + scale / h,
    alpha = (p - 1n) * scale + scale / p - scale / m;
  assert(alpha > scale, "alpha>1");
  assert(d * 2n < scale, "d<1/2");
  assert((p + 1n) * (scale / p - scale / h) > scale, "rank1 occupancy");
  assert(alpha - (Delta - 1n) * d >= d, "single");
  assert(2n * (alpha - (Delta - 1n) * d) >= 3n * d, "endpoint");
  assert(alpha - (Delta - 2n) * d >= 2n * d, "center");
  assert(1n + p * p * (1n + Delta) <= 2n * p ** 4n, "mark multiplier");
  assert(40024n * p ** 9n < m, "mark fraction");
  assert(3n * p - 3n < p * p - p + 1n, "plane fourth");
  C.constantCases++;
}
for (let p = 3n; p <= 2000n; p++) exact(p);
for (let i = 0; i < 2000; i++) exact(3n + BigInt(rnd(2 ** 30)));
assert(sizes.size === 48, "vertex / edge coverage");
C.nonemptySizePairs = sizes.size;
text(C);
