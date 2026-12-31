const C = [5, 7, 9, 10, 14, 18, 19, 20, 25, 28],
  K = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21,
    22, 24, 25, 26, 28,
  ],
  V = [
    17, 20, 19, 18, 21, 18, 7, 14, 25, 28, 10, 14, 28, 10, 14, 5, 10, 7, 14, 9,
    14, 10, 9, 14, 14, 14,
  ],
  M = new Map(K.map((k, i) => [k, V[i]])),
  pc = (x) => x.toString(2).replace(/0/g, "").length,
  rot = (x, i) => {
    i = (i + 5) % 5;
    return ((x << i) | (x >> (5 - i))) & 31;
  },
  type = (x) => ([7, 14, 28, 25, 19].includes(x) ? 1 : 0),
  triples = K.filter((x) => pc(x) == 3),
  as = (v, m) => {
    if (!v) throw Error(m);
  };
let modes = [];
for (let i = 0; i < 5; i++) modes.push([180, (T) => rot(M.get(rot(T, i)), -i)]);
for (let H of triples)
  for (let f of C) modes.push([1, (T) => (T == H ? f : type(H) ? 31 ^ T : T)]);
let count = Array(6).fill(0),
  worst = Array(6).fill(0),
  tested = 0,
  miss = [],
  check = 0;
for (let Y = 0; Y < 32; Y++)
  for (let P of new Set(C.map((f) => f & Y))) {
    count[pc(Y)]++;
    let q = new Map(K.map((T) => [T, 0])),
      p = new Map(K.map((T) => [T, 0])),
      cost = 0,
      minrot = 0;
    for (let [z, d] of modes) {
      let ok = K.filter((T) => (T & Y) == T && (d(T) & Y) == P);
      as(ok.length > 0, "mode failed");
      ok.sort((a, b) => pc(a) - pc(b) || a - b);
      for (let T of ok) q.set(T, q.get(T) + z);
      p.set(ok[0], p.get(ok[0]) + z);
      cost += z * pc(ok[0]);
      if (z == 180) minrot += pc(ok[0]);
      tested++;
    }
    worst[pc(Y)] = Math.max(worst[pc(Y)], minrot);
    let total = 0,
      weighted = 0;
    for (let T of K) {
      let w = 3999 * p.get(T) + q.get(T);
      as(w <= 4000 * q.get(T), "weight");
      total += w;
      weighted += w * pc(T);
      if (pc(T) == 3 && (T & Y) == T && ((T & P) == T || (T & P) == 0)) check++;
    }
    as(
      cost <= 1920 &&
        total >= 4000000 &&
        total <= 4025000 &&
        weighted * 100 < 194 * total,
      "mixture",
    );
    if (pc(Y) >= 3) as(total >= 4000001, "surplus");
    for (let H of triples)
      if ((H & Y) == H && ((H & P) == H || (H & P) == 0))
        as((3999 * p.get(H) + q.get(H)) * 5000000 >= total, "rho");
    if (
      C.filter((f) => f != 14).some((f) => (f & Y) == P) &&
      !K.filter((T) => pc(T) <= 2).some(
        (T) => (T & Y) == T && (M.get(T) & Y) == P,
      )
    )
      miss.push([Y, P]);
  }
let reserve = 0;
for (let x = 0; x <= 100; x++)
  for (let y = 0; y <= 100; y++) {
    let a, b, s;
    if (x == 0) {
      [a, b, s] = [0, 0, 1];
    } else if (y == 0) {
      [a, b, s] = [1, 0, 0];
    } else if (x == 1) {
      [a, b, s] = [1, 1, 1];
    } else if (y == 1) {
      [a, b, s] = [2, 1, 0];
    } else if (y <= x) {
      [a, b, s] = [1, y, 0];
    } else if (x == 2) {
      [a, b, s] = [2, 2, 1];
    } else {
      [a, b, s] = [x, 1, 1];
    }
    as(
      a <= x && b <= y && (s ? a == x : b == y) && a + b <= Math.min(x, y) + 2,
      "reserve budget",
    );
    let plus =
        (a == 0 && b == 0) ||
        (a == 1 && b == 1) ||
        (a == 2 && b == 2) ||
        (a >= 3 && b == 1),
      minus = (a == 1 && b == 0) || (a == 2 && b == 1) || (a == 1 && b >= 2);
    as(plus != minus && plus == !!s && !(a >= 3 && b >= 3), "reserve pattern");
    reserve++;
  }
text({ count, worst, tested, check, miss, reserve });
if (JSON.stringify(miss) !== "[[13,8],[22,2]]")
  throw Error("unexpected missing source-table pairs");
