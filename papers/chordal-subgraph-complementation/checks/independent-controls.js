// Independent chordal-subgraph-complement audit, 31 Dec 2026.
// Replay in JS; no dependence on author code.
let C = {
  bank: 0,
  bankOK: 0,
  wheel: 0,
  wheelOK: 0,
  wheelLift: 0,
  boundary: 0,
  formula: 0,
  formulaOK: 0,
};
function assert(x, m) {
  if (!x) throw Error(m);
}
function graph(n) {
  return Array(n).fill(0n);
}
function edge(A, i, j) {
  A[i] |= 1n << BigInt(j);
  A[j] |= 1n << BigInt(i);
}
function bit(i) {
  return 1n << BigInt(i);
}
function adj(A, i, j) {
  return !!(A[i] & bit(j));
}
function vs(T, n) {
  return Array.from({ length: n }, (_, i) => i).filter((i) => T & bit(i));
}
function independent(A, T) {
  return vs(T, A.length).every((i) => !(A[i] & T));
}
function chordal(A) {
  let R = (1n << BigInt(A.length)) - 1n;
  while (R) {
    let x = -1;
    for (let i = 0; i < A.length; i++)
      if (R & bit(i)) {
        let N = A[i] & R,
          ok = true;
        for (let j of vs(N, A.length))
          if ((N & ~bit(j) & ~A[j]) !== 0n) {
            ok = false;
            break;
          }
        if (ok) {
          x = i;
          break;
        }
      }
    if (x < 0) return false;
    R ^= bit(x);
  }
  return true;
}
function J(A, T) {
  let n = A.length,
    B = graph(n);
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++) {
      let both = !!(T & bit(i)) && !!(T & bit(j)),
        one = !!(T & bit(i)) || !!(T & bit(j));
      if (both || adj(A, i, j) !== one) edge(B, i, j);
    }
  return B;
}
function bank(F, T, U) {
  let n = F.length,
    B = graph(n + 5);
  for (let i = 0; i < n + 5; i++)
    for (let j = i + 1; j < n + 5; j++) {
      let old =
        j < n ? !adj(F, i, j) : i < n ? true : j - i === 1 || j - i === 4;
      let si = i < n ? !(T & bit(i)) : !!(U & (1 << (i - n))),
        sj = j < n ? !(T & bit(j)) : !!(U & (1 << (j - n)));
      if (old !== (si && sj)) edge(B, i, j);
    }
  return B;
}
function wheel(F, b) {
  let n = F.length,
    A = F.concat(graph(5));
  edge(A, b, n);
  for (let i = 0; i < 4; i++) {
    edge(A, n, n + 1 + i);
    edge(A, n + 1 + i, n + 1 + ((i + 1) % 4));
  }
  return A;
}
function induced(A, R) {
  let L = vs(R, A.length),
    B = graph(L.length);
  for (let i = 0; i < L.length; i++)
    for (let j = i + 1; j < L.length; j++)
      if (adj(A, L[i], L[j])) edge(B, i, j);
  return B;
}
function iterateGraphs(n, f) {
  for (let q = 0; q < 2 ** ((n * (n - 1)) / 2); q++) {
    let A = graph(n),
      k = 0;
    for (let i = 0; i < n; i++)
      for (let j = i + 1; j < n; j++, k++) if (q & (1 << k)) edge(A, i, j);
    f(A);
  }
}
for (let n = 0; n <= 4; n++)
  iterateGraphs(n, (F) => {
    for (let q = 0; q < 2 ** n; q++) {
      let T = BigInt(q),
        ok = independent(F, T) && chordal(J(F, T));
      for (let u = 0; u < 32; u++) {
        C.bank++;
        if (chordal(bank(F, T, u))) {
          C.bankOK++;
          assert(ok, "bank soundness");
        }
      }
      assert(chordal(bank(F, T, 15)) === ok, "bank canonical");
      if (!independent(F, T)) continue;
      let R = ((1n << BigInt(n)) - 1n) ^ T,
        D = vs(T, n).reduce((a, t) => a | F[t], 0n) & R;
      if (
        chordal(induced(F, R)) &&
        independent(F, D) &&
        vs(D, n).every((d) =>
          vs(F[d] & R, n).every((x) => !(F[d] & R & ~bit(x) & ~F[x])),
        )
      ) {
        C.boundary++;
        assert(chordal(J(F, T)), "boundary");
      }
      for (let b = 0; b < n; b++) {
        let A = wheel(F, b);
        for (let w = 0; w < 32; w++) {
          let Z = T | (BigInt(w) << BigInt(n));
          if (!independent(A, Z)) continue;
          C.wheel++;
          if (chordal(J(A, Z))) {
            C.wheelOK++;
            assert(!(Z & bit(b)) && !(A[b] & Z), "wheel force");
          }
        }
        if (ok && !(T & bit(b)) && !(F[b] & T)) {
          C.wheelLift++;
          assert(chordal(J(A, T | bit(n + 1) | bit(n + 3))), "wheel lift");
        }
      }
    }
  });
function build(formula) {
  let F = graph(6 * formula.length),
    mid = [],
    last = new Map();
  function newv() {
    F.push(0n);
    return F.length - 1;
  }
  function path(u, v) {
    let a = newv(),
      b = newv(),
      c = newv();
    edge(F, u, a);
    edge(F, a, b);
    edge(F, b, c);
    edge(F, c, v);
    mid.push(b);
  }
  function xor(u, v) {
    path(u, v);
    path(u, v);
    let a = newv(),
      b = newv(),
      c = newv();
    edge(F, a, b);
    edge(F, b, c);
    edge(F, a, c);
    edge(F, u, a);
    edge(F, c, v);
    mid.push(b);
  }
  for (let j = 0; j < formula.length; j++) {
    let ports = [];
    for (let i = 0; i < 3; i++) {
      let p = 6 * j + 2 * i,
        n = p + 1,
        x = Math.abs(formula[j][i]);
      xor(p, n);
      if (last.has(x)) xor(last.get(x), n);
      last.set(x, p);
      ports.push(formula[j][i] > 0 ? p : n);
    }
    for (let i = 0; i < 3; i++) path(ports[i], ports[(i + 1) % 3]);
  }
  return [F, mid];
}
let formulas = [
  [[1, 2, 3]],
  [
    [1, 2, 3],
    [-1, -2, -3],
  ],
  [
    [1, -2, 3],
    [-1, 2, 4],
  ],
  [
    [1, 2, 3],
    [-1, -2, 3],
    [1, -3, 4],
  ],
];
for (let f of formulas) {
  let [F, mid] = build(f),
    nv = Math.max(...f.flat().map(Math.abs));
  for (let a = 0; a < 2 ** nv; a++) {
    let T = 0n;
    for (let j = 0; j < f.length; j++)
      for (let i = 0; i < 3; i++)
        T |= bit(6 * j + 2 * i + (a & (1 << (Math.abs(f[j][i]) - 1)) ? 0 : 1));
    let sat = f.every((cl) =>
      cl.some((x) => !!(a & (1 << (Math.abs(x) - 1))) === x > 0),
    );
    C.formula++;
    assert(chordal(J(F, T)) === sat, "base formula");
    if (sat) {
      C.formulaOK++;
      let A = F;
      for (let b of mid) {
        let n = A.length;
        A = wheel(A, b);
        T |= bit(n + 1) | bit(n + 3);
      }
      assert(chordal(J(A, T)), "full wheel formula");
      assert(chordal(bank(A, T, 15)), "literal G formula");
    }
  }
}
text(C);
