// Author controls for SC-to-chordal. Generic graph construction and MCS;
// no assumption of wheel, XOR, clause, or bank formulas in the chordality oracle.
let C = {
  mcs: 0,
  mcsLiteral: 0,
  bank: 0,
  bankSolutions: 0,
  bankGlue: 0,
  wheel: 0,
  wheelSolutions: 0,
  wheelLift: 0,
  xor: 0,
  baseMasks: 0,
  baseYes: 0,
  full: 0,
  fullYes: 0,
  maxVertices: 0,
};
function check(x, m) {
  if (!x) throw Error(m);
}
function graph(n, e = []) {
  let a = Array.from({ length: n }, () => new Uint8Array(n));
  for (let [u, v] of e) a[u][v] = a[v][u] = 1;
  return a;
}
function chord(a) {
  C.mcs++;
  let n = a.length,
    s = new Int32Array(n),
    o = new Int32Array(n);
  o.fill(-1);
  for (let k = 0; k < n; k++) {
    let v = -1;
    for (let i = 0; i < n; i++) if (o[i] < 0 && (v < 0 || s[i] > s[v])) v = i;
    let p = -1;
    for (let i = 0; i < n; i++)
      if (a[v][i] && o[i] >= 0 && (p < 0 || o[i] > o[p])) p = i;
    if (p >= 0)
      for (let i = 0; i < n; i++)
        if (i !== p && a[v][i] && o[i] >= 0 && !a[p][i]) return false;
    o[v] = k;
    for (let i = 0; i < n; i++) if (a[v][i] && o[i] < 0) s[i]++;
  }
  return true;
}
function literal(a) {
  let n = a.length;
  for (let m = 0; m < 1 << n; m++) {
    let V = [];
    for (let i = 0; i < n; i++) if ((m >> i) & 1) V.push(i);
    if (V.length < 4 || V.some((v) => V.reduce((z, u) => z + a[v][u], 0) !== 2))
      continue;
    let seen = new Set([V[0]]),
      Q = [V[0]];
    for (let x of Q)
      for (let y of V)
        if (a[x][y] && !seen.has(y)) {
          seen.add(y);
          Q.push(y);
        }
    if (seen.size === V.length) return false;
  }
  return true;
}
function allGraphs(n, fn) {
  let e = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) e.push([i, j]);
  for (let m = 0; m < 1 << e.length; m++) fn(e.filter((_, k) => (m >> k) & 1));
}
for (let n = 0; n <= 5; n++)
  allGraphs(n, (e) => {
    let a = graph(n, e);
    check(chord(a) === literal(a), "MCS mismatch");
    C.mcsLiteral++;
  });
function independent(a, T) {
  for (let i of T) for (let j of T) if (a[i][j]) return false;
  return true;
}
function J(a, T) {
  let n = a.length,
    H = graph(n);
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++)
      H[i][j] = H[j][i] = !T.has(i) && !T.has(j) ? a[i][j] : 1 - a[i][j];
  return H;
}
function fullG(F) {
  let n = F.length,
    G = graph(n + 5);
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++) G[i][j] = G[j][i] = 1 - F[i][j];
  for (let i = 0; i < n; i++)
    for (let j = n; j < n + 5; j++) G[i][j] = G[j][i] = 1;
  for (let j = 0; j < 5; j++)
    G[n + j][n + ((j + 1) % 5)] = G[n + ((j + 1) % 5)][n + j] = 1;
  return G;
}
function toggled(G, U) {
  let a = G.map((row) => row.slice());
  for (let i of U) for (let j of U) if (i < j) a[i][j] = a[j][i] = 1 - a[i][j];
  return a;
}
function bits(n, m, offset = 0) {
  return Array.from({ length: n }, (_, i) => i)
    .filter((i) => (m >> i) & 1)
    .map((i) => i + offset);
}
for (let n = 0; n <= 4; n++)
  allGraphs(n, (e) => {
    let F = graph(n, e),
      G = fullG(F);
    for (let m = 0; m < 1 << n; m++) {
      let T = new Set(bits(n, m)),
        S = bits(n, (1 << n) - 1 - m);
      let good = independent(F, T) && chord(J(F, T));
      for (let b = 0; b < 32; b++) {
        let U = new Set(S.concat(bits(5, b, n))),
          ok = chord(toggled(G, U));
        C.bank++;
        if (ok) {
          C.bankSolutions++;
          check(good, "bank failed implication");
        }
        if (b === 15) {
          C.bankGlue++;
          check(ok === good, "bank canonical mismatch");
        }
      }
    }
  });
function attachWheel(n, e, b) {
  let z = n,
    r = [n + 1, n + 2, n + 3, n + 4];
  return {
    n: n + 5,
    e: e.concat(
      [[b, z]],
      r.map((v) => [z, v]),
      r.map((v, i) => [v, r[(i + 1) % 4]]),
    ),
    T: [r[0], r[2]],
    z,
    r,
  };
}
for (let n = 1; n <= 4; n++)
  allGraphs(n, (e) => {
    let A = graph(n, e);
    for (let b = 0; b < n; b++) {
      let W = attachWheel(n, e, b),
        F = graph(W.n, W.e);
      for (let m = 0; m < 1 << n; m++) {
        let T0 = new Set(bits(n, m));
        if (!independent(A, T0)) continue;
        let oldGood = chord(J(A, T0)),
          cond = !T0.has(b) && [...T0].every((t) => !A[b][t]);
        for (let r = 0; r < 32; r++) {
          let T = new Set([...T0, ...bits(5, r, n)]);
          if (!independent(F, T)) continue;
          C.wheel++;
          if (chord(J(F, T))) {
            C.wheelSolutions++;
            check(cond && oldGood && !T.has(W.z), "wheel forcing fail");
          }
        }
        if (oldGood && cond) {
          C.wheelLift++;
          check(chord(J(F, new Set([...T0, ...W.T]))), "wheel converse fail");
        }
      }
    }
  });
class Builder {
  constructor(n) {
    this.n = n;
    this.e = [];
    this.mid = [];
    this.wheelT = [];
  }
  add() {
    return this.n++;
  }
  edge(u, v) {
    this.e.push([u, v]);
  }
  path(u, v) {
    let a = this.add(),
      b = this.add(),
      c = this.add();
    this.edge(u, a);
    this.edge(a, b);
    this.edge(b, c);
    this.edge(c, v);
    this.mid.push(b);
  }
  triangle(u, v) {
    let a = this.add(),
      b = this.add(),
      c = this.add();
    this.edge(u, a);
    this.edge(a, b);
    this.edge(b, c);
    this.edge(c, a);
    this.edge(c, v);
    this.mid.push(b);
  }
  xor(u, v) {
    this.path(u, v);
    this.path(u, v);
    this.triangle(u, v);
  }
  clause(u, v, w) {
    this.path(u, v);
    this.path(v, w);
    this.path(w, u);
  }
  finish() {
    for (let b of this.mid) {
      let W = attachWheel(this.n, this.e, b);
      this.n = W.n;
      this.e = W.e;
      this.wheelT.push(...W.T);
    }
  }
}
{
  let b = new Builder(2);
  b.xor(0, 1);
  let A = graph(b.n, b.e);
  for (let m = 0; m < 4; m++) {
    let T = new Set(bits(2, m));
    check(chord(J(A, T)) === (m === 1 || m === 2), "XOR base");
    C.xor++;
  }
  b.finish();
  let F = graph(b.n, b.e);
  for (let m = 0; m < 4; m++) {
    let T = new Set(bits(2, m).concat(b.wheelT));
    check(chord(J(F, T)) === (m === 1 || m === 2), "XOR full");
    C.xor++;
  }
}
function formula(clauses) {
  let k = clauses.length * 3,
    b = new Builder(2 * k),
    last = new Map(),
    ports = [],
    occ = [];
  for (let i = 0; i < k; i++) {
    let p = 2 * i,
      n = p + 1,
      v = clauses[(i / 3) | 0][i % 3];
    occ.push(v);
    b.xor(p, n);
    let key = Math.abs(v);
    if (last.has(key)) b.xor(last.get(key), n);
    last.set(key, p);
    ports.push(v > 0 ? p : n);
  }
  for (let i = 0; i < k; i += 3) b.clause(ports[i], ports[i + 1], ports[i + 2]);
  return { b, ports, occ, k };
}
function valid(T, P) {
  let seen = new Map();
  for (let i = 0; i < P.k; i++) {
    let p = T.has(2 * i),
      n = T.has(2 * i + 1);
    if (p === n) return false;
    let v = Math.abs(P.occ[i]);
    if (seen.has(v) && seen.get(v) !== p) return false;
    seen.set(v, p);
  }
  for (let i = 0; i < P.k; i += 3)
    if (!P.ports.slice(i, i + 3).some((x) => T.has(x))) return false;
  return true;
}
function assignment(P, bits) {
  let T = new Set();
  for (let i = 0; i < P.k; i++)
    T.add(2 * i + ((bits >> (Math.abs(P.occ[i]) - 1)) & 1 ? 0 : 1));
  return T;
}
let seed = 19413;
const rng = (n) =>
  (((seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0) / 2 ** 32) * n) | 0;
let cases = [
  [[1, 2, 3]],
  [
    [1, 2, 3],
    [-1, -2, -3],
  ],
  [
    [1, -2, 3],
    [-1, 2, -3],
  ],
  [
    [1, 2, 3],
    [1, -2, -3],
    [-1, 2, -3],
    [-1, -2, 3],
  ],
];
cases.push(
  Array.from({ length: 8 }, (_, m) =>
    [1, 2, 3].map((v) => ((m >> (v - 1)) & 1 ? v : -v)),
  ),
);
for (let r = 0; r < 5; r++)
  cases.push(
    Array.from({ length: 3 }, () => [1, 2, 3].map((v) => (rng(2) ? v : -v))),
  );
for (let ci = 0; ci < cases.length; ci++) {
  let P = formula(cases[ci]),
    A = graph(P.b.n, P.b.e);
  // Eight clauses give 48 ports. A Number bitwise shift only covers 32.
  let samples =
    ci < 2
      ? Array.from({ length: 1 << (2 * P.k) }, (_, i) => bits(2 * P.k, i))
      : Array.from({ length: 80 }, () =>
          Array.from({ length: 2 * P.k }, (_, i) => i).filter(() => rng(2)),
        );
  if (2 * P.k > 32) {
    const ports = samples.map((xs) => new Set(xs));
    for (let i = 32; i < 2 * P.k; i++) {
      check(
        ports.some((v) => v.has(i)) && ports.some((v) => !v.has(i)),
        "high port missing",
      );
      check(
        ports.some((v) => v.has(i) !== v.has(i - 32)),
        "aliased port",
      );
    }
  }
  for (let ids of samples) {
    let T = new Set(ids);
    let ok = chord(J(A, T));
    check(ok === valid(T, P), "base validity");
    C.baseMasks++;
    if (ok) C.baseYes++;
  }
  P.b.finish();
  let F = graph(P.b.n, P.b.e),
    G = fullG(F);
  C.maxVertices = Math.max(C.maxVertices, G.length);
  for (let m = 0; m < 8; m++) {
    let T = assignment(P, m),
      ok = valid(T, P);
    T = new Set([...T, ...P.b.wheelT]);
    check(independent(F, T), "canonical independence");
    let U = new Set(
      Array.from({ length: F.length }, (_, i) => i)
        .filter((i) => !T.has(i))
        .concat(bits(5, 15, F.length)),
    );
    let a = toggled(G, U);
    check(chord(a) === ok, "full formula");
    C.full++;
    if (ok) C.fullYes++;
  }
}
console.log(JSON.stringify(C));
