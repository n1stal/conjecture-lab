let seed = 12787712;
function rnd(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
}
function pc(x) {
  let n = 0;
  while (x) {
    x &= x - 1;
    n++;
  }
  return n;
}
function bin(n, k) {
  if (k < 0 || k > n) return 0n;
  let z = 1n;
  for (let i = 1; i <= k; i++) z = (z * BigInt(n + 1 - i)) / BigInt(i);
  return z;
}
function gcd(a, b) {
  while (b) {
    let t = a % b;
    a = b;
    b = t;
  }
  return a;
}
function sumrecip(vals) {
  let a = 0n,
    b = 1n;
  for (let d of vals) {
    a = a * d + b;
    b *= d;
    let g = gcd(a, b);
    a /= g;
    b /= g;
  }
  return [a, b];
}
let C = {
  cases: 0,
  smallMasks: 0,
  kernelPairChecks: 0,
  privateWitnesses: 0,
  groupPairs: 0,
  weightedGroups: 0,
  colors: 0,
  replacements: 0,
  neighborCharges: 0,
  exactBounds: 0,
};
function run(n, r, k, H) {
  let all = (1 << n) - 1,
    small = [];
  for (let s = 0; s <= all; s++) if (pc(s) <= k) small.push(s);
  C.smallMasks += small.length;
  function hit(s, F) {
    return F.every((e) => s & e);
  }
  function minhit(s, F) {
    if (!hit(s, F)) return false;
    for (let t = s; t; t &= t - 1) if (hit(s ^ (t & -t), F)) return false;
    return true;
  }
  let truth = small.filter((s) => hit(s, H)),
    min = truth.filter((s) => minhit(s, H)),
    U = min.reduce((a, b) => a | b, 0),
    G = [...H];
  for (let i = G.length - 1; i >= 0; i--) {
    let Q = G.filter((x, j) => i !== j);
    if (small.every((s) => hit(s, Q) === hit(s, G))) G = Q;
  }
  if (
    small.filter((s) => hit(s, G)).join() !== truth.join() ||
    small.filter((s) => minhit(s, G)).join() !== min.join()
  )
    throw Error("kernel");
  let B = G.map((e, i) =>
    small.find(
      (s) =>
        !(s & e) &&
        hit(
          s,
          G.filter((x, j) => i !== j),
        ),
    ),
  );
  for (let i = 0; i < G.length; i++)
    for (let j = 0; j < G.length; j++) {
      C.kernelPairChecks++;
      if (!!(G[i] & B[j]) !== (i !== j)) throw Error("setpairs");
    }
  let [num, den] = sumrecip(G.map((e, i) => bin(pc(e) + pc(B[i]), pc(e))));
  if (num > den || BigInt(G.length) > bin(k + r, r))
    throw Error("kernel bound");
  let deg = Array(n).fill(0);
  for (let e of G) for (let v = 0; v < n; v++) if ((e >> v) & 1) deg[v]++;
  for (let d = 1; d <= Math.min(4, Math.max(1, G.length)); d++) {
    let thin = 0;
    for (let v = 0; v < n; v++) if (deg[v] <= d) thin |= 1 << v;
    let groups = new Map(),
      bad = [];
    for (let v = 0; v < n; v++)
      if (((U & thin) >> v) & 1) {
        let bit = 1 << v,
          cands = [];
        for (let s of min)
          if (s & bit) for (let e of G) if ((e & s) === bit) cands.push([s, e]);
        C.privateWitnesses += cands.length;
        let best = cands.find(([s, e]) => pc(e & thin) === 1);
        if (best) {
          let [s, e] = best,
            D = e ^ bit,
            g = groups.get(D) || [];
          g.push([bit, s]);
          groups.set(D, g);
        } else {
          if (!cands.length) throw Error("no witness");
          bad.push([bit, ...cands[0]]);
        }
      }
    let L = [...groups].map(([D, g], i) => {
      let padded = BigInt(D);
      for (let j = 0; j < r - 1 - pc(D); j++)
        padded |= 1n << BigInt(n + i * r + j);
      return { D, g, padded };
    });
    let pairs = [],
      W = 0;
    for (let od of L) {
      let s = od.g[0][1],
        w = od.g.length;
      if (od.g.some(([b]) => !(s & b)) || s & od.D) throw Error("same group");
      let R = BigInt(s & ~thin),
        miss = 0;
      for (let e of L)
        if (e !== od && !(R & e.padded)) {
          if (e.g.some(([b]) => !(s & b))) throw Error("missed group");
          let x = e.padded & ~od.padded;
          if (!x) throw Error("pad");
          R |= x & -x;
          miss++;
        }
      function pop(x) {
        let n = 0;
        while (x) {
          x &= x - 1n;
          n++;
        }
        return n;
      }
      if (R & od.padded || pop(R) > k - w) throw Error("weighted size");
      pairs.push(R);
      W += w;
      C.weightedGroups++;
    }
    for (let i = 0; i < L.length; i++)
      for (let j = 0; j < L.length; j++) {
        C.groupPairs++;
        if (!!(L[i].padded & pairs[j]) !== (i !== j))
          throw Error("weighted cross");
      }
    let [a, b] = sumrecip(L.map((e) => bin(k - e.g.length + r - 1, r - 1)));
    if (a > b) throw Error("weight inequality");
    let M = 0n;
    for (let w = 1; w <= k; w++) {
      let z = BigInt(w) * bin(k - w + r - 1, r - 1);
      if (z > M) M = z;
    }
    if (BigInt(W) > M) throw Error("weight sum");
    C.exactBounds++;
    // Check random color outcomes and literal witness charging on every selected bad witness which splits.
    for (let trial = 0; trial < 8; trial++) {
      let black = 0;
      for (let v = 0; v < n; v++)
        if ((thin >> v) & 1 && rnd(3) === 0) black |= 1 << v;
      let white = thin & ~black,
        F = G.filter((e) => e & black && e & white),
        J = [...new Set(F.map((e) => e & ~black))];
      C.colors++;
      for (let [x, s, e] of bad)
        if (F.includes(e)) {
          let h = s;
          for (let v = 0; v < n; v++)
            if ((h >> v) & 1 && hit(h ^ (1 << v), F)) h ^= 1 << v;
          if (!(h & x) || !minhit(h, F)) throw Error("bad minimal");
          let S = h & ~black;
          for (let E of F)
            if (!(S & (E & ~black))) {
              let t = E & white;
              S |= t & -t;
            }
          if (!hit(S, J) || pc(S) > d * k) throw Error("replace");
          for (let v = 0; v < n; v++)
            if ((S >> v) & 1 && hit(S ^ (1 << v), J)) S ^= 1 << v;
          if (!minhit(S, J)) throw Error("new min");
          C.replacements++;
          if (!(S & x)) {
            let t = e & S;
            if (!t || t & h || t & ~white) throw Error("private charge");
            C.neighborCharges++;
          }
        }
    }
  }
  C.cases++;
}
for (let n = 1; n <= 4; n++) {
  let edges = Array.from({ length: (1 << n) - 1 }, (_, i) => i + 1);
  for (let h = 0; h < 1 << edges.length; h += n === 4 ? 71 : 1) {
    let F = edges.filter((e, i) => (h >> i) & 1);
    for (let k = 0; k <= n; k++) run(n, n, k, F);
  }
}
for (let i = 0; i < 1200; i++) {
  let n = 3 + rnd(8),
    r = 2 + rnd(Math.min(4, n - 1)),
    k = rnd(n + 1),
    H = [];
  for (let m = 0; m < 2 * n; m++) {
    let e = 0,
      size = 1 + rnd(r);
    while (pc(e) < size) e |= 1 << rnd(n);
    if (!H.includes(e)) H.push(e);
  }
  run(n, r, k, H);
}
text(C);
