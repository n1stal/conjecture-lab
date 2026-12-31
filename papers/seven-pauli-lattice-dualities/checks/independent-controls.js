// Independent literal binary row-rank and commutation controls
let cases = 0,
  pairs = 0,
  rows = 0;
function ck(x, m) {
  if (!x) throw Error(m);
}
function rank(A) {
  let piv = new Map();
  for (let a of A) {
    while (a) {
      let i = a.toString(2).length - 1;
      if (piv.has(i)) a ^= piv.get(i);
      else {
        piv.set(i, a);
        break;
      }
    }
  }
  return piv.size;
}
function odd(a) {
  let p = 0;
  while (a) {
    a &= a - 1n;
    p ^= 1;
  }
  return p;
}
function run(X, Z, xr, zr, label) {
  ck(rank(X) == xr, label + " X");
  ck(rank(Z) == zr, label + " Z");
  for (let x of X)
    for (let z of Z) {
      ck(!odd(x & z), label + " commute");
      pairs++;
    }
  cases++;
  rows += X.length + Z.length;
}
const mod = (a, n) => ((a % n) + n) % n,
  bit = (i) => 1n << BigInt(i);
for (let L = 1; L <= 10; L++) {
  let X = [],
    Z = [],
    q = (i, j) => bit(i + (L + 1) * j);
  for (let i = 0; i < L; i++)
    for (let j = 0; j < L; j++)
      ((i + j) % 2 ? Z : X).push(
        q(i, j) ^ q(i + 1, j) ^ q(i, j + 1) ^ q(i + 1, j + 1),
      );
  for (let i of [-1, L])
    for (let j = 0; j < L; j++)
      if (!mod(i + j, 2))
        X.push(q(i == -1 ? 0 : L, j) ^ q(i == -1 ? 0 : L, j + 1));
  for (let j of [-1, L])
    for (let i = 0; i < L; i++)
      if (mod(i + j, 2))
        Z.push(q(i, j == -1 ? 0 : L) ^ q(i + 1, j == -1 ? 0 : L));
  ck(X.length + Z.length == (L + 1) ** 2 - 1, "surface count");
  run(X, Z, X.length, Z.length, "surface" + L);
}
for (let N of [2, 4, 6, 8, 10, 12]) {
  let F = Array(N * N).fill(0n);
  function face(i, j) {
    let t = Math.floor(j / N);
    return mod(i + (t * N) / 2, N) + N * mod(j, N);
  }
  let k = 0;
  for (let i = 0; i < N; i++)
    for (let j = 0; j < N; j++)
      for (let tri of [
        [
          [i, j],
          [i + 1, j],
          [i, j + 1],
        ],
        [
          [i + 1, j + 1],
          [i + 1, j],
          [i, j + 1],
        ],
      ]) {
        for (let [x, y] of tri) F[face(x, y)] ^= bit(k);
        k++;
      }
  let r = N * N - (N % 3 ? 0 : 2);
  run(F, F, r, r, "color" + N);
}
for (let L = 2; L <= 5; L++)
  for (let cyl of [false, true]) {
    let V = [],
      ids = new Map();
    let H = cyl ? L + 1 : L,
      shift = (v, a, d = 1) => v.map((w, b) => (a == b ? w + d : w));
    function key(v, a) {
      return [mod(v[0], L), mod(v[1], L), cyl ? v[2] : mod(v[2], L), a].join(
        ",",
      );
    }
    for (let i = 0; i < L; i++)
      for (let j = 0; j < L; j++)
        for (let z = 0; z < H; z++) {
          let v = [i, j, z];
          V.push(v);
          for (let a = 0; a < 3; a++)
            if (!(cyl && a == 2 && z == L)) ids.set(key(v, a), ids.size);
        }
    function e(v, a) {
      let t = ids.get(key(v, a));
      ck(t !== undefined, "edge");
      return bit(t);
    }
    function star(v, A) {
      return A.reduce((s, a) => s ^ e(v, a) ^ e(shift(v, a, -1), a), 0n);
    }
    function cube(v) {
      let r = 0n;
      for (let a = 0; a < 3; a++) {
        let [b, c] = [0, 1, 2].filter((j) => j != a);
        for (let i of [0, 1])
          for (let j of [0, 1]) r ^= e(shift(shift(v, b, i), c, j), a);
      }
      return r;
    }
    function face(v, a, b) {
      return e(v, a) ^ e(v, b) ^ e(shift(v, a), b) ^ e(shift(v, b), a);
    }
    if (cyl) {
      let X = [],
        Z = [];
      for (let v of V) {
        if (v[2] < L) X.push(cube(v));
        if (v[2] > 0 && v[2] < L)
          for (let ab of [
            [1, 2],
            [0, 1],
            [0, 2],
          ])
            Z.push(star(v, ab));
      }
      run(X, Z, L * (L * L - 1), (L - 1) * (2 * L * L - 1), "Xcube" + L);
    } else {
      let X = V.map((v) => star(v, [0, 1, 2])),
        Z = V.flatMap((v) =>
          [
            [0, 1],
            [0, 2],
            [1, 2],
          ].map(([a, b]) => face(v, a, b)),
        );
      run(X, Z, L ** 3 - 1, 2 * L ** 3 - 2, "toric" + L);
      if (L % 2 == 0) {
        let R = [],
          B = [],
          RX = [],
          BZ = [];
        for (let v of V) {
          let p = v.reduce((x, y) => x + y) % 2;
          (p ? B : R).push(cube(v));
          for (let i of [0, 1])
            for (let j of [0, 1])
              for (let k of [0, 1])
                if ((p + i + j + k) % 2) {
                  let w = v.map((x, a) => x + [i, j, k][a]);
                  let t = [i, j, k].reduce(
                    (r, d, a) => r ^ e(shift(w, a, -d), a),
                    0n,
                  );
                  (p ? BZ : RX).push(t);
                }
        }
        run(R, B, L ** 3 / 2 - 1, L ** 3 / 2 - 1, "stabs" + L);
        run(RX, BZ, (3 * L ** 3) / 2, (3 * L ** 3) / 2, "checks" + L);
      }
    }
  }
function mul(a, b) {
  let r = 0;
  while (b) {
    if (b & 1) r ^= a;
    b >>= 1;
    a <<= 1;
    if (a & 4) a ^= 7;
  }
  return r;
}
function trim(a) {
  while (a.length && !a.at(-1)) a.pop();
  return a;
}
function gcd(a, b) {
  while (b.length) {
    let r = a.slice(),
      inv = [0, 1, 3, 2][b.at(-1)];
    while (r.length >= b.length) {
      let t = mul(r.at(-1), inv),
        d = r.length - b.length;
      for (let i = 0; i < b.length; i++) r[i + d] ^= mul(t, b[i]);
      trim(r);
    }
    a = b;
    b = r;
  }
  return a;
}
function poly(L, w) {
  let a = [1];
  for (let j = 0; j < L; j++) {
    let b = Array(a.length + 1).fill(0);
    for (let i = 0; i < a.length; i++) {
      b[i] ^= a[i];
      b[i + 1] ^= mul(a[i], w);
    }
    a = b;
  }
  a[0] ^= 1;
  return a;
}
let h = [];
for (let L of [3, 5, 7, 15, 31, 63, 255, 341, 455]) {
  let d = gcd(gcd(poly(L, 1), poly(L, 2)), poly(L, 3)).length - 1;
  h.push([L, d, 4 * d - 2]);
}
ck(h.find((a) => a[0] == 341)[1] == 61, "Haah341");
ck(h.find((a) => a[0] == 455)[1] == 49, "Haah455");
text({ cases, pairs, rows, h });
