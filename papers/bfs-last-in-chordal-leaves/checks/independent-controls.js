"use strict";
// Independent BFS queue process: branch on permutations of newly enqueued neighbors.
// Test leaf property only after complete queue generation, not via author pruning.
const assert = (ok, msg, data) => {
  if (!ok) throw Error(msg + " " + JSON.stringify(data));
};
function perms(a, cb, k = 0) {
  if (k === a.length) {
    cb(a);
    return;
  }
  for (let i = k; i < a.length; i++) {
    [a[k], a[i]] = [a[i], a[k]];
    perms(a, cb, k + 1);
    [a[k], a[i]] = [a[i], a[k]];
  }
}
function enumerate(A, r, cb) {
  let n = A.length;
  function go(q, i, S) {
    if (i === q.length) {
      if (q.length === n) cb(q);
      return;
    }
    let fresh = [];
    for (let v = 0; v < n; v++) if (A[q[i]][v] && !S.has(v)) fresh.push(v);
    for (const v of fresh) S.add(v);
    perms(fresh, (b) => go(q.concat(b), i + 1, S));
    for (const v of fresh) S.delete(v);
  }
  go([r], 0, new Set([r]));
}
function leaves(A, q) {
  let L = new Set(q.slice(1));
  for (let j = 1; j < q.length; j++)
    for (let i = j - 1; i >= 0; i--)
      if (A[q[j]][q[i]]) {
        L.delete(q[i]);
        break;
      }
  return L;
}
function distances(A, r) {
  let q = [r],
    d = Array(A.length).fill(-1);
  d[r] = 0;
  for (let i = 0; i < q.length; i++)
    for (let v = 0; v < A.length; v++)
      if (A[q[i]][v] && d[v] < 0) {
        d[v] = d[q[i]] + 1;
        q.push(v);
      }
  return d;
}
function bfsLiteral(A, q) {
  let found = new Set([q[0]]),
    j = 1;
  for (let i = 0; i < q.length; i++) {
    let fresh = new Set();
    for (let v = 0; v < A.length; v++)
      if (A[q[i]][v] && !found.has(v)) fresh.add(v);
    for (let z = 0, m = fresh.size; z < m; z++) {
      if (!fresh.has(q[j])) return false;
      fresh.delete(q[j]);
      found.add(q[j++]);
    }
  }
  return j === q.length;
}
function reroot(A, q, t) {
  let r = q.find((v) => A[t][v]),
    d = distances(A, r),
    p = Array(A.length);
  q.forEach((v, i) => {
    p[v] = i;
  });
  let z = [r];
  for (let i = 1; i <= Math.max(...d); i++) {
    let group = q.filter((v) => d[v] === i);
    group.sort((a, b) => {
      let pa = z.findIndex((v) => A[a][v]),
        pb = z.findIndex((v) => A[b][v]);
      return pa - pb || p[a] - p[b];
    });
    z.push(...group);
  }
  return z;
}
function sets(A, r, t) {
  let d = distances(A, r),
    L = d.map((x, v) => (x === 1 ? v : -1)).filter((v) => v >= 0 && v !== t),
    U = d.map((x, v) => (x === 2 ? v : -1)).filter((v) => v >= 0),
    S = new Set(L.filter((v) => !A[t][v]));
  for (const x of S) for (const y of L) if (A[x][y]) S.add(y);
  let F = L.filter((v) => !S.has(v)),
    bad = new Set(U.filter((v) => A[t][v] && ![...S].some((x) => A[v][x])));
  return { S, F, U, bad };
}
function allGreedy(A, r, t) {
  let { S, F, U, bad } = sets(A, r, t);
  function group(p, H) {
    let D = U.filter((v) => A[p][v] && !H.has(v)),
      Z = new Set(D.filter((v) => !bad.has(v) || [...H].some((x) => A[x][v])));
    for (const x of Z) for (const y of D) if (A[x][y]) Z.add(y);
    return Z.size === D.length ? D : null;
  }
  function rec(F, H) {
    if (!F.length) return new Set([Boolean(group(t, H))]);
    let out = new Set();
    for (const p of F) {
      let D = group(p, H);
      if (D)
        for (const x of rec(
          F.filter((v) => v !== p),
          new Set([...H, ...D]),
        ))
          out.add(x);
    }
    if (!out.size) out.add(false);
    return out;
  }
  return rec(F, new Set());
}
function chordalByCycles(A) {
  let n = A.length; // independent forbidden induced cycle test
  for (let mask = 0; mask < 2 ** n; mask++) {
    let V = Array.from({ length: n }, (_, i) => i).filter(
      (i) => (mask >> i) & 1,
    );
    if (V.length < 4 || !V.every((v) => V.filter((w) => A[v][w]).length === 2))
      continue;
    let Z = new Set([V[0]]);
    for (const v of Z) for (const w of V) if (A[v][w]) Z.add(w);
    if (Z.size === V.length) return false;
  }
  return true;
}
let graphs = 0,
  orders = 0,
  leafWitnesses = 0,
  farWitnesses = 0,
  adjDecisions = 0,
  greedyChoices = 0,
  suffixChecks = 0,
  negativeTargets = 0,
  positiveTargets = 0;
function check(A) {
  let n = A.length;
  if (distances(A, 0).includes(-1) || !chordalByCycles(A)) return;
  graphs++;
  let rootLeaf = Array.from({ length: n }, () => new Set()),
    suffix = Array.from({ length: n }, () => new Set());
  for (let r = 0; r < n; r++) {
    let S = Array.from({ length: n }, (_, t) =>
      A[r][t] ? sets(A, r, t).S : null,
    );
    enumerate(A, r, (q) => {
      orders++;
      for (const t of leaves(A, q)) {
        leafWitnesses++;
        rootLeaf[r].add(t);
        if (!A[r][t]) {
          farWitnesses++;
          let z = reroot(A, q, t);
          assert(
            A[z[0]][t] && bfsLiteral(A, z) && leaves(A, z).has(t),
            "reroot fails",
            { A, q, t, z },
          );
          continue;
        }
        let later = q.slice(q.indexOf(t) + 1).filter((v) => A[r][v]);
        assert(
          later.every((v) => S[t].has(v)),
          "forced prefix fails",
          { A, q, t, later },
        );
        if (later.length === S[t].size) suffix[r].add(t);
      }
    });
  }
  for (let t = 0; t < n; t++) {
    let yes = false,
      global = rootLeaf.some((L) => L.has(t));
    for (let r = 0; r < n; r++)
      if (A[r][t]) {
        let oracle = rootLeaf[r].has(t),
          normalized = suffix[r].has(t);
        suffixChecks++;
        assert(oracle === normalized, "normalization fails", { A, t, r });
        let choices = allGreedy(A, r, t);
        greedyChoices += choices.size;
        adjDecisions++;
        assert(
          choices.size === 1 && choices.has(oracle),
          "greedy order failure",
          { A, t, r, oracle, choices: [...choices] },
        );
        yes ||= oracle;
      }
    assert(global === yes, "global mismatch", { A, t });
    if (global) positiveTargets++;
    else negativeTargets++;
  }
}
function matrix(n) {
  return Array.from({ length: n }, () => Array(n).fill(false));
}
for (let n = 2; n <= 5; n++) {
  let E = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) E.push([i, j]);
  for (let m = 0; m < 2 ** E.length; m++) {
    let A = matrix(n);
    E.forEach(([i, j], k) => {
      if ((m >> k) & 1) A[i][j] = A[j][i] = true;
    });
    check(A);
  }
}
let seed = 0x5eedc0de;
function rnd() {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return (seed >>> 0) / 4294967296;
}
for (let trial = 0; trial < 500; trial++) {
  let n = 6 + Math.floor(rnd() * 3),
    A = matrix(n),
    density = [0.12, 0.35, 0.6, 0.85][trial % 4];
  for (let v = 1; v < n; v++) {
    let cl = [Math.floor(rnd() * v)],
      cand = Array.from({ length: v }, (_, i) => i);
    while (cand.length) {
      let k = Math.floor(rnd() * cand.length),
        x = cand.splice(k, 1)[0];
      if (!cl.includes(x) && cl.every((y) => A[x][y]) && rnd() < density)
        cl.push(x);
    }
    for (const x of cl) A[v][x] = A[x][v] = true;
  }
  check(A);
}
console.log({
  graphs,
  orders,
  leafWitnesses,
  farWitnesses,
  adjDecisions,
  greedyChoices,
  suffixChecks,
  negativeTargets,
  positiveTargets,
});
