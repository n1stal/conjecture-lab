// Independent checks of reduced edge families, color replacement, weighted bases, and the known lower construction.
let seed = 1234567;
function rnd(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
}
function assert(x, s) {
  if (!x) throw Error(s);
}
function bits(x) {
  let out = [];
  while (x) {
    let b = x & -x;
    out.push(b);
    x ^= b;
  }
  return out;
}
const pc = (x) => bits(x).length;
function choose(n, k) {
  if (k < 0 || n < k) return 0n;
  let v = 1n;
  for (let i = 1; i <= k; i++) v = (v * BigInt(n - i + 1)) / BigInt(i);
  return v;
}
function hitters(H, n, k) {
  let a = [];
  for (let x = 0; x < 1 << n; x++)
    if (pc(x) <= k && H.every((e) => e & x)) a.push(x);
  return a;
}
function mins(H, n, k) {
  return hitters(H, n, k).filter((x) =>
    bits(x).every((b) => H.some((e) => (e & x) === b)),
  );
}
const union = (a) => a.reduce((x, y) => x | y, 0);
function reduce(H, n, k) {
  let before = hitters(H, n, k).join(",");
  let G = H.slice();
  for (let i = G.length - 1; i >= 0; i--) {
    let Q = G.filter((_, j) => i !== j);
    if (hitters(Q, n, k).join(",") === before) G = Q;
  }
  return G;
}
function minimalize(H, s) {
  for (let b of bits(s)) if (H.every((e) => e & (s ^ b))) s ^= b;
  return s;
}
let count = {
  families: 0,
  kernels: 0,
  colors: 0,
  minimalReplacements: 0,
  discardedWitnesses: 0,
  weightedGroups: 0,
  pairTests: 0,
  lowerWitnessTerms: 0,
};
function test(H, n, r, k, d) {
  count.families++;
  let G = reduce(H, n, k),
    before = mins(H, n, k),
    after = mins(G, n, k);
  assert(before.join(",") === after.join(","), "min preserve");
  assert(BigInt(G.length) <= choose(k + r, r), "edge bound");
  count.kernels++;
  let U = union(after),
    all = (1 << n) - 1,
    thin = 0;
  for (let x of bits(all)) if (G.filter((e) => e & x).length <= d) thin |= x;
  let fat = all ^ thin,
    assigned = [],
    bad = 0;
  for (let x of bits(U & thin)) {
    let poss = [];
    for (let s of after)
      if (s & x) for (let f of G) if ((f & s) === x) poss.push({ x, s, f });
    assert(poss.length, "private");
    let z = poss.find((z) => (z.f & thin) === x) || poss[0];
    if ((z.f & thin) !== x) bad |= x;
    else assigned.push(z);
  }
  let totalE = 0,
    allColors = 0;
  for (let black = thin; ; black = (black - 1) & thin) {
    let white = thin ^ black,
      F = G.filter((e) => e & black && e & white),
      J = [...new Set(F.map((e) => e & ~black))],
      MF = mins(F, n, k),
      MJ = mins(J, n, Math.min(n, d * k)),
      UJ = union(MJ);
    count.colors++;
    allColors++;
    totalE += pc(union(MF));
    for (let s of MF) {
      let a = s & ~black;
      for (let e of J) if (!(e & a)) a |= e & white & -(e & white);
      assert(pc(a) <= d * k, "budget");
      let sp = minimalize(J, a);
      assert(MJ.includes(sp), "min reduced");
      count.minimalReplacements++;
      for (let x of bits(s & ~sp)) {
        let e = F.find((e) => (s & e) === x);
        let y = e & sp & ~black;
        assert(y && !(y & s) && !(y & ~white), "white replacement");
        assert(y & UJ, "member reduced union");
        count.discardedWitnesses++;
      }
    }
    if (black === 0) break;
  }
  assert(2 * totalE >= pc(bad) * allColors, "color expectation");
  let groups = new Map();
  for (let z of assigned) {
    let b = z.f & fat;
    if (!groups.has(b)) groups.set(b, { base: b, s: z.s, w: 0, L: 0 });
    let g = groups.get(b);
    g.w++;
    g.L |= z.x;
  }
  let P = [...groups.values()],
    cursor = n;
  for (let g of P) {
    count.weightedGroups++;
    assert((g.s & g.L) === g.L && !(g.s & g.base), "own group");
    g.A = bits(g.base).map((b) => Math.log2(b));
    while (g.A.length < r - 1) g.A.push(cursor++);
    g.B = new Set(bits(g.s & fat).map((b) => Math.log2(b)));
    for (let h of P)
      if (h !== g && !(g.s & h.base)) {
        assert((g.s & h.L) === h.L, "other group");
      }
  }
  for (let g of P)
    for (let h of P)
      if (g !== h && !h.A.some((x) => g.B.has(x))) {
        let q = h.A.find((x) => !g.A.includes(x));
        assert(q !== undefined, "padded difference");
        g.B.add(q);
      }
  for (let g of P) {
    assert(
      g.B.size <= k - g.w && !g.A.some((x) => g.B.has(x)),
      "pair disjoint budget",
    );
    for (let h of P)
      if (g !== h) {
        count.pairTests++;
        assert(
          h.A.some((x) => g.B.has(x)),
          "cross pair",
        );
      }
  }
  let den = P.map((g) => choose(k - g.w + r - 1, r - 1)),
    prod = den.reduce((a, b) => a * b, 1n);
  assert(den.reduce((a, b) => a + prod / b, 0n) <= prod, "weighted inequality");
  let M = 0n;
  for (let w = 1; w <= k; w++) {
    let v = BigInt(w) * choose(k - w + r - 1, r - 1);
    if (v > M) M = v;
  }
  assert(BigInt(assigned.length) <= M, "remaining bound");
}
for (let n = 1; n <= 3; n++) {
  let es = Array.from({ length: (1 << n) - 1 }, (_, i) => i + 1);
  for (let z = 0; z < 1 << es.length; z++) {
    let H = es.filter((_, j) => z & (1 << j));
    for (let k = 1; k <= n; k++)
      for (let d = 1; d <= 2; d++) test(H, n, Math.max(2, ...H.map(pc)), k, d);
  }
}
for (let z = 0; z < 420; z++) {
  let n = 4 + rnd(4),
    r = 2 + rnd(Math.min(4, n) - 1),
    H = [];
  for (let x = 1; x < 1 << n; x++) if (pc(x) <= r && rnd(5) === 0) H.push(x);
  test(H, n, r, 1 + rnd(n), 1 + rnd(3));
}
function subsets(n, q) {
  let a = [];
  for (let x = 0; x < 1 << n; x++) if (pc(x) === q) a.push(x);
  return a;
}
for (let r = 2; r <= 5; r++)
  for (let k = 1; k <= 7; k++)
    for (let w = 1; w <= k; w++) {
      let m = k - w + r - 1,
        C = (1 << m) - 1,
        ds = subsets(m, r - 1);
      for (let d of ds) {
        for (let e of ds) if (e !== d) assert(e & (C ^ d), "lower distinct");
        assert(pc(C ^ d) + w === k, "lower budget");
        count.lowerWitnessTerms += w;
      }
    }
console.log(count);
