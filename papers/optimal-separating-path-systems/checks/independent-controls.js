// Independent cold finite controls: exact Boolean cycles, split-side witnesses,
// independent source-cycle search and padded-block search; not a hardness proof.
"use strict";
const A = (c, m) => {
  if (!c) throw Error(m);
};
let stats = {
  cube: 0,
  cubeEdges: 0,
  source: 0,
  sourceYes: 0,
  sourceNo: 0,
  blockStates: 0,
  weak: 0,
  covered: 0,
  vertices: 0,
  edgeChecks: 0,
  signatureChecks: 0,
  peo: 0,
  segmentPatterns: 0,
};
function cycle(d) {
  let a = [0, 7, 1, 3, 2, 6, 4, 5];
  for (let k = 3; k < d; k += 2) {
    let n = a.length,
      F = (i, t) => a[i] + t * n,
      inner = (t) => Array.from({ length: n - 2 }, (_, i) => F(i + 1, t));
    a = [
      F(0, 0),
      ...inner(3),
      F(n - 1, 3),
      ...inner(1).reverse(),
      F(0, 1),
      F(0, 3),
      F(0, 2),
      ...inner(2),
      F(n - 1, 2),
      F(n - 1, 0),
      F(n - 1, 1),
      ...inner(0).reverse(),
    ];
  }
  let n = 2 ** d;
  A(
    a.length === n &&
      new Set(a).size === n &&
      Math.min(...a) === 0 &&
      Math.max(...a) === n - 1,
    "cube permutation",
  );
  A(a[0] === 0 && a[1] === n - 1, "extremes");
  for (let i = 0; i < n; i++) {
    let x = a[i],
      y = a[(i + 1) % n];
    A(x !== y && (i % 2 ? (x | y) === x : (x | y) === y), "alternation");
    stats.cubeEdges++;
  }
  stats.cube++;
  return a.slice(1).concat(a[0]);
}
function perms(a) {
  if (a.length === 0) return [[]];
  return a.flatMap((v, i) =>
    perms(a.slice(0, i).concat(a.slice(i + 1))).map((z) => [v, ...z]),
  );
}
function sourceCycle(M) {
  let m = M.length,
    C = perms(Array.from({ length: m - 1 }, (_, i) => i + 1)),
    I = perms(Array.from({ length: m }, (_, i) => i));
  for (let X of C) {
    let c = [0, ...X, 0];
    for (let q of I)
      if (q.every((j, i) => M[c[i]][j] && M[c[i + 1]][j]))
        return q.flatMap((j, i) => ["c" + c[i], "i" + j]).concat("z");
  }
  return null;
}
function block(M) {
  let m = M.length,
    d = 3;
  while (2 ** d - 1 < 2 * m + 5) d += 2;
  let b = 2 ** d - 1,
    g = new Map(),
    C = new Set();
  function add(v, c) {
    g.set(v, new Set());
    if (c) C.add(v);
  }
  function e(u, v) {
    g.get(u).add(v);
    g.get(v).add(u);
  }
  for (let i = 0; i < m; i++) {
    add("c" + i, true);
    add("i" + i, false);
  }
  add("z", true);
  for (let i = 0; i < m; i++)
    for (let j = 0; j < m; j++)
      if (M[i][j]) {
        e("c" + i, "i" + j);
        if (i === 0) e("z", "i" + j);
      }
  let left = [],
    right = [],
    cur = "c0";
  for (let j = 0; j < b - (2 * m + 3); j++) {
    let v = "l" + j;
    add(v, j % 2 === 1);
    e(cur, v);
    left.push(v);
    cur = v;
  }
  cur = "z";
  for (let j = 0; j < 2; j++) {
    let v = "r" + j;
    add(v, j % 2 === 1);
    e(cur, v);
    right.push(v);
    cur = v;
  }
  A(g.size === b && 2 * C.size === b + 1, "balance");
  A(
    [...g].every(([v, nb]) => [...nb].every((w) => C.has(w) !== C.has(v))),
    "bipartite",
  );
  return { g, C, left, right, b, d };
}
function literalHP(B) {
  let { g, left, right } = B,
    s = left.at(-1),
    t = right.at(-1),
    seen = new Set([s]);
  function dfs(v) {
    stats.blockStates++;
    if (v === t) return seen.size === g.size;
    for (let w of g.get(v))
      if (!seen.has(w)) {
        seen.add(w);
        if (dfs(w)) return true;
        seen.delete(w);
      }
    return false;
  }
  return dfs(s);
}
function certificate(M, h) {
  let B = block(M),
    { g, C, left, right, b, d } = B,
    path = [...left.slice().reverse(), ...h, ...right];
  A(
    path.length === b &&
      new Set(path).size === b &&
      path.slice(1).every((v, i) => g.get(v).has(path[i])),
    "literal padded certificate",
  );
  const W = 4 * (b + 1),
    labels = cycle(d + 2),
    loc = new Map(),
    clique = new Set(),
    orig = new Map(),
    portal = "0:" + path[0],
    del = "3:f",
    P = [];
  for (let z = 0; z < 4; z++) {
    let a = path.map((v) => z + ":" + v),
      f = z + ":f";
    P.push(a);
    for (let i = 0; i < b; i++) {
      loc.set(a[i], labels[z * (b + 1) + i]);
      orig.set(a[i], new Set([...g.get(path[i])].map((w) => z + ":" + w)));
      if (C.has(path[i])) clique.add(a[i]);
    }
    loc.set(f, labels[z * (b + 1) + b]);
    clique.add(f);
    orig.set(f, new Set());
  }
  A(loc.get(portal) === W - 1 && loc.get(del) === 0, "portal/filler");
  const sideEdge = (v, w) =>
    v !== w && ((clique.has(v) && clique.has(w)) || orig.get(v).has(w));
  const base = Array.from({ length: d + 2 }, (_, j) => {
    let rs = [];
    for (let z = 0; z < 4; z++) {
      let run = [];
      for (let v of P[z]) {
        if (loc.get(v) & (2 ** j)) run.push(v);
        else if (run.length) {
          rs.push(run);
          run = [];
        }
      }
      if (run.length) rs.push(run);
      let f = z + ":f";
      if (loc.get(f) & (2 ** j)) rs.push([f]);
    }
    A(
      rs.every((r) => clique.has(r[0]) && clique.has(r.at(-1))),
      "endpoints",
    );
    let k = rs.findIndex((r) => r.includes(portal)),
      r = rs.splice(k, 1)[0];
    A(r[0] === portal, "portal endable");
    // Deliberately reverse other runs/order, to check independence of concatenation choices.
    let p = rs
      .reverse()
      .flatMap((v) => v.slice().reverse())
      .concat(r.slice().reverse());
    A(
      p.length === W / 2 && p.at(-1) === portal && p.every((v) => v !== del),
      "bit support",
    );
    return p;
  });
  let whole = P.flatMap((r, z) => [z + ":f", ...r.slice().reverse()]);
  for (let covered of [false, true]) {
    let sig = new Map();
    for (let t of [0, 1])
      for (let v of loc.keys())
        if (!(covered && t === 1 && v === del)) sig.set(t + "|" + v, 0);
    let edge = (u, v) => {
      let [a, x] = u.split("|"),
        [b, y] = v.split("|");
      return a === b ? sideEdge(x, y) : x === portal && y === portal;
    };
    let ps = [
      ...base.map((p) =>
        p
          .map((v) => "0|" + v)
          .concat(
            p
              .slice()
              .reverse()
              .map((v) => "1|" + v),
          ),
      ),
      whole.map((v) => "0|" + v),
    ];
    for (let k = 0; k < ps.length; k++) {
      let p = ps[k];
      A(p.length === W && new Set(p).size === W, "simple length");
      p.forEach((v, i) => {
        A(sig.has(v), "deleted or invalid");
        sig.set(v, sig.get(v) + 2 ** k);
        if (i) {
          A(edge(p[i - 1], v), "edge");
          stats.edgeChecks++;
        }
      });
    }
    let vals = new Set(sig.values());
    A(
      vals.size === sig.size && vals.size === 2 * W - (covered ? 1 : 0),
      "distinct signatures",
    );
    for (let i = covered ? 1 : 0; i < 2 * W; i++) {
      A(vals.has(i), "signature missing");
      stats.signatureChecks++;
    }
    // PEO: independent vertices of each side, all other clique vertices, two portals.
    let keys = [...sig.keys()],
      remain = new Set(keys);
    let order = keys
      .filter((v) => !clique.has(v.split("|")[1]))
      .concat(
        keys.filter(
          (v) => clique.has(v.split("|")[1]) && v.split("|")[1] !== portal,
        ),
        ["0|" + portal, "1|" + portal],
      );
    // Use only small graphs for literal quadratic neighborhood clique check.
    if (W <= 128) {
      for (let v of order) {
        remain.delete(v);
        let nb = [...remain].filter((w) => edge(v, w));
        for (let i = 0; i < nb.length; i++)
          for (let j = 0; j < i; j++) A(edge(nb[i], nb[j]), "nonchordal PEO");
      }
      stats.peo++;
    }
    stats.vertices += sig.size;
    stats[covered ? "covered" : "weak"]++;
  }
}
function test(M) {
  let h = sourceCycle(M),
    B = block(M);
  A(!!h === literalHP(B), "source-block equivalence");
  stats.source++;
  stats[h ? "sourceYes" : "sourceNo"]++;
  if (h) certificate(M, h);
}
for (let m = 2; m <= 3; m++)
  for (let q = 0; q < 2 ** (m * m); q++)
    test(
      Array.from({ length: m }, (_, i) =>
        Array.from({ length: m }, (_, j) => (q >> (i * m + j)) & 1),
      ),
    );
let seed = 0x9e3779b9;
function rng() {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return seed >>> 0;
}
for (let m = 4; m <= 6; m++)
  for (let j = 0; j < 40; j++) {
    let M = Array.from({ length: m }, () =>
      Array.from({ length: m }, () => (rng() % 100 < 42 ? 1 : 0)),
    );
    if (j % 2 === 0)
      for (let k = 0; k < m; k++) M[k][k] = M[(k + 1) % m][k] = 1;
    test(M);
  }
for (let m of [14, 29]) {
  let M = Array.from({ length: m }, (_, i) =>
    Array.from({ length: m }, (_, j) => +(i === j || i === (j + 1) % m)),
  );
  let h = Array.from({ length: m }, (_, i) => ["c" + i, "i" + i])
    .flat()
    .concat("z");
  certificate(M, h);
}
for (let d = 3; d <= 15; d += 2) cycle(d);
// Independent run accounting: enumerate strings with explicit C/C gaps and I separators.
for (let c = 1; c <= 12; c++)
  for (let gaps = 0; gaps < 2 ** (c - 1); gaps++) {
    let i = 0,
      cc = 0;
    for (let j = 0; j < c - 1; j++) {
      if ((gaps >> j) & 1) i++;
      else cc++;
    }
    A(c - i === 1 + cc, "segment gap identity");
    stats.segmentPatterns++;
  }
console.log(JSON.stringify(stats));
