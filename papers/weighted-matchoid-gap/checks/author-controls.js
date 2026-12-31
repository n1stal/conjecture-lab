// Standalone author diagnostics for strict p-matchoid gap, private Dec31 2026.
function assert(c, msg) {
  if (!c) throw Error(msg);
}
let seed = 0x5ca7a31;
function rnd(n) {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return (seed >>> 0) % n;
}
function pc(x) {
  let c = 0;
  while (x) {
    x &= x - 1;
    c++;
  }
  return c;
}
function subs(n) {
  return Array.from({ length: 1 << n }, (_, i) => i);
}
let listCases = 0,
  listChoices = 0;
function listTest(A, B, C, d, n) {
  let a = Math.max(0, d - pc(A & ~C)),
    b = Math.max(0, d - pc(B & ~C)),
    lower = Math.max(a, b, a + b - pc(A & B & C));
  assert(lower <= pc(C) - d, "continuous formula");
  let ok = false;
  for (let U = A; ; U = (U - 1) & A) {
    if (pc(U) === d) {
      for (let V = B; ; V = (V - 1) & B) {
        if (pc(V) === d) {
          listChoices++;
          if (pc(C & ~(U | V)) >= d) {
            ok = true;
            break;
          }
        }
        if (!V) break;
      }
    }
    if (ok || !U) break;
  }
  assert(ok, "actual list P3 choices");
  listCases++;
}
for (let n = 2; n <= 7; n++)
  for (let d = 1; 2 * d <= n; d++) {
    let all = subs(n);
    let ends = all.filter((x) => 2 * pc(x) >= 3 * d),
      mids = all.filter((x) => pc(x) >= 2 * d);
    for (let i = 0; i < ends.length; i++)
      for (let j = i; j < ends.length; j++)
        for (let C of mids) listTest(ends[i], ends[j], C, d, n);
  }
for (let t = 0; t < 5000; t++) {
  let n = 8 + rnd(5),
    d = 1 + rnd(Math.floor(n / 2)),
    A = 0,
    B = 0,
    C = 0;
  while (2 * pc(A) < 3 * d) A |= 1 << rnd(n);
  while (2 * pc(B) < 3 * d) B |= 1 << rnd(n);
  while (pc(C) < 2 * d) C |= 1 << rnd(n);
  for (let a = 0; a < 3; a++) {
    A |= 1 << rnd(n);
    B |= 1 << rnd(n);
    C |= 1 << rnd(n);
  }
  listTest(A, B, C, d, n);
}
let refinedCases = 0,
  rankChecks = 0,
  feasibleChecks = 0,
  rank1Blocks = 0,
  tightChecks = 0;
function rank(M, S) {
  let B = Array(8).fill(0),
    d = 0;
  for (let i = 0; i < M.length; i++)
    if ((S >> i) & 1) {
      let v = M[i];
      while (v) {
        let j = 31 - Math.clz32(v);
        if (B[j]) v ^= B[j];
        else {
          B[j] = v;
          d++;
          break;
        }
      }
    }
  return d;
}
for (let t = 0; t < 1200; t++) {
  let n = 2 + rnd(8),
    r = 1 + rnd(6),
    M = Array.from({ length: n }, () => 1 + rnd((1 << r) - 1)),
    A = subs(n),
    R = A.map((S) => rank(M, S)),
    all = (1 << n) - 1,
    k = R[all],
    bases = A.filter((S) => pc(S) === k && R[S] === k),
    sample = Array.from({ length: 2 + rnd(8) }, () => bases[rnd(bases.length)]),
    U = sample.reduce((a, b) => a | b, 0),
    x = M.map((_, i) => sample.reduce((s, B) => s + ((B >> i) & 1), 0)),
    D = sample.length;
  function mass(S) {
    return x.reduce((s, w, i) => s + ((S >> i) & 1 ? w : 0), 0);
  }
  let T = A.filter((S) => (S & ~U) === 0 && mass(S) === D * R[S]);
  assert(T.includes(0), "empty tight");
  let chain = [0];
  for (;;) {
    let last = chain.at(-1),
      v = T.filter((S) => S !== last && (S & last) === last).sort(
        (a, b) => pc(a) - pc(b),
      )[0];
    if (v === undefined) break;
    chain.push(v);
  }
  let blocks = [];
  for (let j = 1; j < chain.length; j++)
    blocks.push([chain[j - 1], chain[j] ^ chain[j - 1]]);
  if (U !== chain.at(-1)) blocks.push([chain.at(-1), U ^ chain.at(-1)]);
  for (let S of T) {
    for (let [prefix, B] of blocks)
      if (S & B) assert((S & B) === B, "tight set union of blocks");
    tightChecks++;
  }
  for (let [prefix, B] of blocks) {
    let q = R[prefix | B] - R[prefix];
    if (q === 1) rank1Blocks++;
    for (let S of A)
      if ((S & ~B) === 0) {
        let a = R[prefix | S] - R[prefix];
        assert(mass(S) <= D * a, "fractional minor feasibility");
        if (q === 1 && S) assert(a === 1, "positive rank1 loopfree");
        rankChecks++;
      }
  }
  for (let S of A)
    if (!(S & ~U)) {
      let ok = blocks.every(
        ([prefix, B]) => R[prefix | (S & B)] - R[prefix] === pc(S & B),
      );
      if (ok) assert(R[S] === pc(S), "refined independent implies original");
      feasibleChecks++;
    }
  refinedCases++;
}
let geometricCases = 0,
  pointPairs = 0,
  linePairs = 0;
for (let q of [2, 3, 5, 7, 11, 13]) {
  let P = [];
  for (let x = 0; x < q; x++) for (let y = 0; y < q; y++) P.push([1, x, y]);
  for (let y = 0; y < q; y++) P.push([0, 1, y]);
  P.push([0, 0, 1]);
  let N = q * q + q + 1,
    L = P.map((a) =>
      P.map((b, j) =>
        a.reduce((s, z, i) => s + z * b[i], 0) % q === 0 ? j : -1,
      ).filter((j) => j >= 0),
    );
  assert(
    P.length === N && L.every((S) => S.length === q + 1),
    "plane line count",
  );
  for (let i = 0; i < N; i++)
    for (let j = i + 1; j < N; j++) {
      assert(
        L.filter((S) => S.includes(i) && S.includes(j)).length === 1,
        "point pair",
      );
      pointPairs++;
      assert(L[i].filter((v) => L[j].includes(v)).length === 1, "line pair");
      linePairs++;
    }
  assert(N % (q + 1) === 1, "global divisibility");
  geometricCases++;
}
let constantCases = 0;
for (let P = 3n; P <= 10000n; P++) {
  let T = P * (P - 1n),
    etaDen = 100n * P ** 3n,
    epsDen = 1000000n * P ** 10n;
  assert(etaDen > P * (P + 1n), "band lower >1/(p+1)");
  assert(
    2n * P * etaDen + P * (2n * T + 1n) * epsDen <= etaDen * epsDen,
    "endpoint slack",
  );
  assert(
    P * etaDen + P * T * epsDen <= etaDen * epsDen,
    "singleton/middle slack",
  );
  assert(40024n < 1000000n * P, "mark fraction");
  constantCases++;
}
// Earlier raw-density barrier: partition-matroid extreme point with S/X<1/3, not gap counterexample.
let Z = [
    [1, 2, 0, 3, 4, 1, 4, 4, 1, 3, 0, 2, 3, 0, 1, 2, 0],
    [1, 0, 4, 3, 4, 2, 2, 2, 4, 0, 3, 3, 0, 1, 0, 1, 1],
    [0, 4, 4, 3, 2, 1, 3, 1, 0, 1, 0, 0, 4, 3, 1, 2, 2],
    [0, 3, 0, 2, 1, 3, 0, 4, 2, 2, 1, 1, 4, 1, 4, 3, 0],
  ],
  x = [1, 3, 3, 5, 3, 3, 3, 4, 4, 1, 2, 3, 4, 2, 2, 4, 3],
  mat = Z.flatMap((row) =>
    Array.from({ length: 5 }, (_, j) => row.map((i) => +(i === j))),
  );
assert(
  mat.every((row) => row.reduce((s, a, j) => s + a * x[j], 0) === 10),
  "density example exact row",
);
assert(
  x.reduce((s, y) => s + y * y, 0) * 3 <
    (100 * x.reduce((s, y) => s + y, 0)) / 10,
  "density ratio",
);
let mod = 1009,
  inv = (x) => {
    let a = 1;
    for (let p = mod - 2; p; p >>= 1) {
      if (p & 1) a = (a * x) % mod;
      x = (x * x) % mod;
    }
    return a;
  },
  R = 0;
for (let j = 0; j < x.length; j++) {
  let i = mat.findIndex((a, k) => k >= R && a[j]);
  if (i === -1) continue;
  [mat[i], mat[R]] = [mat[R], mat[i]];
  let u = inv(mat[R][j]);
  mat[R] = mat[R].map((v) => (v * u) % mod);
  for (let i = R + 1; i < mat.length; i++) {
    let b = mat[i][j];
    mat[i] = mat[i].map((v, k) => (v - b * mat[R][k] + mod * mod) % mod);
  }
  R++;
}
assert(R === 17, "density extreme rank");
text({
  listCases,
  listChoices,
  refinedCases,
  rankChecks,
  feasibleChecks,
  rank1Blocks,
  tightChecks,
  geometricCases,
  pointPairs,
  linePairs,
  constantCases,
  densityExampleRank: R,
});
