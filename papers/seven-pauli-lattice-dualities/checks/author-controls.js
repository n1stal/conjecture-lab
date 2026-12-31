function verify() {
  let modelCases = 0,
    pairs = 0,
    rowsTested = 0;
  function req(b, m) {
    if (!b) throw Error(m);
  }
  function bit(i) {
    return 1n << BigInt(i);
  }
  function sum(a) {
    return a.reduce((x, y) => x ^ y, 0n);
  }
  function rank(a) {
    let B = new Map();
    for (let x of a) {
      while (x) {
        let k = x.toString(2).length - 1;
        if (B.has(k)) x ^= B.get(k);
        else {
          B.set(k, x);
          break;
        }
      }
    }
    return B.size;
  }
  function parity(x) {
    let p = 0;
    while (x) {
      x &= x - 1n;
      p ^= 1;
    }
    return p;
  }
  function test(name, X, Z, rx, rz) {
    req(rank(X) == rx, name + " X " + rank(X) + " != " + rx);
    req(rank(Z) == rz, name + " Z");
    for (let x of X)
      for (let z of Z) {
        req(!parity(x & z), name + " commutation");
        pairs++;
      }
    modelCases++;
    rowsTested += X.length + Z.length;
  }
  for (let L = 2; L <= 7; L++) {
    let N = L * L,
      n = N * N; // hex down/up elementary triangles over triangular quotient
    let F = Array(N).fill(0n),
      mod = (x) => ((x % L) + L) % L; // L here even sample only
    if (L % 2 == 0) {
      for (let j = 0; j < L; j++)
        for (let i = 0; i < L; i++) {
          function face(x, y) {
            if (y == L) {
              y = 0;
              x += L / 2;
            }
            return mod(x) + L * y;
          }
          let q = 2 * (i + L * j);
          for (let f of [face(i, j), face(i + 1, j), face(i, j + 1)])
            F[f] ^= bit(q);
          for (let f of [face(i + 1, j + 1), face(i + 1, j), face(i, j + 1)])
            F[f] ^= bit(q + 1);
        }
      test("color " + L, F, F, N - 2 * +(L % 3 == 0), N - 2 * +(L % 3 == 0));
    }
  }
  for (let L = 1; L <= 12; L++) {
    let X = [],
      Z = [],
      bitv = (x, y) => bit(x + (L + 1) * y);
    for (let y = 0; y < L; y++)
      for (let x = 0; x < L; x++)
        ((x + y) % 2 ? Z : X).push(
          sum([bitv(x, y), bitv(x + 1, y), bitv(x, y + 1), bitv(x + 1, y + 1)]),
        );
    for (let y = 0; y < L; y++)
      for (let x of [0, L]) {
        let out = x == 0 ? -1 : L;
        if ((out + y) % 2 == 0) X.push(bitv(x, y) ^ bitv(x, y + 1));
      }
    for (let x = 0; x < L; x++)
      for (let y of [0, L]) {
        let out = y == 0 ? -1 : L;
        if (Math.abs(x + out) % 2 == 1) Z.push(bitv(x, y) ^ bitv(x + 1, y));
      }
    req(X.length + Z.length == (L + 1) ** 2 - 1, "surface count");
    test("surface " + L, X, Z, X.length, Z.length);
  }
  for (let L = 2; L <= 6; L++) {
    let mod = (x) => ((x % L) + L) % L,
      vertex = (x, y, z) => mod(x) + L * mod(y) + L * mod(z) * L,
      E = (x, y, z, d) => bit(3 * vertex(x, y, z) + d);
    function edge(a, d) {
      return E(...a, d);
    }
    function plus(a, d, t = 1) {
      let b = a.slice();
      b[d] += t;
      return b;
    }
    function star(a) {
      return sum(
        [0, 1, 2].flatMap((d) => [edge(a, d), edge(plus(a, d, -1), d)]),
      );
    }
    function cube(a) {
      return sum(
        [0, 1, 2].flatMap((d) => {
          let [e, f] = [0, 1, 2].filter((k) => k != d);
          return [0, 1].flatMap((i) =>
            [0, 1].map((j) => edge(plus(plus(a, e, i), f, j), d)),
          );
        }),
      );
    }
    let X = [],
      Z = [],
      SX = [],
      SZ = [],
      CX = [],
      CZ = [];
    for (let z = 0; z < L; z++)
      for (let y = 0; y < L; y++)
        for (let x = 0; x < L; x++) {
          let a = [x, y, z];
          X.push(star(a));
          for (let d = 0; d < 3; d++)
            for (let e = d + 1; e < 3; e++)
              Z.push(
                sum([
                  edge(a, d),
                  edge(a, e),
                  edge(plus(a, d), e),
                  edge(plus(a, e), d),
                ]),
              );
          if (L % 2 == 0) {
            let color = (x + y + z) % 2;
            (color ? SZ : SX).push(cube(a));
            for (let i = 0; i < 8; i++) {
              let p = [i & 1, (i >> 1) & 1, (i >> 2) & 1];
              if ((p[0] + p[1] + p[2] + color) % 2 != 1) continue;
              let v = a.map((t, d) => t + p[d]);
              (color ? CZ : CX).push(
                sum([0, 1, 2].map((d) => edge(plus(v, d, -p[d]), d))),
              );
            }
          }
        }
    test("toric " + L, X, Z, L ** 3 - 1, 2 * L ** 3 - 2);
    if (L % 2 == 0) {
      test(
        "subsystem stabilizers " + L,
        SX,
        SZ,
        L ** 3 / 2 - 1,
        L ** 3 / 2 - 1,
      );
      test("subsystem checks " + L, CX, CZ, (3 * L ** 3) / 2, (3 * L ** 3) / 2);
    }
    let EI = new Map(),
      idx = 0;
    function Q(a, d) {
      let [x, y, z] = a;
      if (d == 2) req(z >= 0 && z < L, "vertical bounds");
      else req(z >= 0 && z <= L, "horizontal bounds");
      let k = mod(x) + "," + mod(y) + "," + z + "," + d;
      if (!EI.has(k)) EI.set(k, idx++);
      return bit(EI.get(k));
    }
    let XX = [],
      ZZ = [];
    for (let z = 0; z < L; z++)
      for (let y = 0; y < L; y++)
        for (let x = 0; x < L; x++) {
          let a = [x, y, z];
          XX.push(
            sum(
              [0, 1, 2].flatMap((d) => {
                let [e, f] = [0, 1, 2].filter((k) => k != d);
                return [0, 1].flatMap((i) =>
                  [0, 1].map((j) => Q(plus(plus(a, e, i), f, j), d)),
                );
              }),
            ),
          );
        }
    for (let z = 1; z < L; z++)
      for (let y = 0; y < L; y++)
        for (let x = 0; x < L; x++) {
          let a = [x, y, z];
          for (let [d, e] of [
            [1, 2],
            [0, 1],
            [0, 2],
          ])
            ZZ.push(
              sum([
                Q(a, d),
                Q(plus(a, d, -1), d),
                Q(a, e),
                Q(plus(a, e, -1), e),
              ]),
            );
        }
    test("xcube " + L, XX, ZZ, L * (L * L - 1), (L - 1) * (2 * L * L - 1));
    req(idx == 3 * L ** 3 + 2 * L ** 2, "xcube n");
  }
  return { modelCases, pairs, rowsTested };
}
text(verify());
