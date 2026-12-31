// Standalone Node or JS isolate; exact finite local certificate + literal baseline checks.
const pc = (x) => x.toString(2).replaceAll("0", "").length;
const rot = (x, i) => ((x << i) | (x >> (5 - i))) & 31;
const C = [];
for (let i = 0; i < 5; i++) {
  C.push(
    (1 << i) | (1 << (i + 2) % 5),
    (1 << i) | (1 << (i + 1) % 5) | (1 << (i + 2) % 5),
  );
}
function typ(T) {
  if (pc(T) !== 3) return -1;
  for (let i = 0; i < 5; i++) if (T === rot(7, i)) return 1;
  return 0;
}
const M = new Map([
  [0, 17],
  [1, 20],
  [2, 19],
  [3, 18],
  [4, 21],
  [5, 18],
  [6, 7],
  [7, 14],
  [8, 25],
  [9, 28],
  [10, 10],
  [11, 14],
  [12, 28],
  [13, 10],
  [14, 14],
  [16, 5],
  [17, 10],
  [18, 7],
  [19, 14],
  [20, 9],
  [21, 14],
  [22, 10],
  [24, 9],
  [25, 14],
  [26, 14],
  [28, 14],
]);
const messages = Array.from({ length: 32 }, (_, T) => T).filter(
  (T) => pc(T) <= 3,
);
if (M.size !== 26 || messages.some((T) => !M.has(T))) throw Error("table");
const samples = [];
for (let Y = 0; Y < 32; Y++)
  for (let p of new Set(C.map((f) => f & Y))) samples.push({ Y, p });
if (samples.length !== 176) throw Error("samples");
const modes = [];
for (let i = 0; i < 5; i++)
  modes.push({
    w: 180,
    F: (T) => rot(M.get(rot(T, i)), (5 - i) % 5),
    base: true,
  });
for (let T of messages)
  if (pc(T) === 3)
    for (let f of C) {
      const s = typ(T);
      modes.push({
        w: 1,
        F: (S) => (S === T ? f : s === 1 ? 31 ^ S : S),
        base: false,
      });
    }
if (modes.length !== 105 || modes.reduce((a, m) => a + m.w, 0) !== 1000)
  throw Error("modes");
let checks = 0,
  maxRotSum = 0,
  maxMix = 0,
  minQExtra = 1e9,
  maxMean = 0,
  maxW = 0,
  markerChecks = 0,
  projectionCounts = [0, 0, 0, 0, 0, 0];
for (let { Y, p } of samples) {
  projectionCounts[pc(Y)]++;
  let P = Array(32).fill(0),
    Q = Array(32).fill(0),
    rs = 0,
    ms = 0;
  for (let mode of modes) {
    let ok = messages.filter((T) => !(T & ~Y) && (mode.F(T) & Y) === p);
    checks += messages.length;
    if (!ok.length) throw Error("uncovered local sample");
    ok.sort((a, b) => pc(a) - pc(b) || a - b);
    P[ok[0]] += mode.w;
    for (let T of ok) Q[T] += mode.w;
    ms += mode.w * pc(ok[0]);
    if (mode.base) rs += pc(ok[0]);
  }
  if (
    rs > 9 ||
    ms > 1920 ||
    P.reduce((a, b) => a + b, 0) !== 1000 ||
    P.some((p, T) => p > Q[T])
  )
    throw Error("min cost bounds");
  maxRotSum = Math.max(maxRotSum, rs);
  maxMix = Math.max(maxMix, ms);
  let W = Q.map((q, T) => 3999 * P[T] + q),
    tot = W.reduce((a, b) => a + b, 0),
    cost = W.reduce((a, w, T) => a + pc(T) * w, 0);
  if (tot < 4000000 || 100 * cost > 194 * tot) throw Error("weighted mean");
  maxMean = Math.max(maxMean, cost / tot);
  maxW = Math.max(maxW, tot);
  if (pc(Y) >= 3) {
    if (tot < 4000001) throw Error("missing excess");
    minQExtra = Math.min(minQExtra, Q.reduce((a, b) => a + b, 0) - 1000);
  }
  // Homogeneous triple exists only for appropriate geometric type; every such exact T has q>=1/1000.
  for (let T of messages)
    if (pc(T) === 3 && !(T & ~Y) && ((p & T) === T || !(p & T))) {
      if (
        typ(T) !== ((p & T) === T ? 1 : 0) ||
        Q[T] < 1 ||
        5000000 * W[T] < tot
      )
        throw Error("marker");
      markerChecks++;
    }
}
function baseline(S) {
  let pos = [],
    neg = [];
  for (let i = 0; i < S.length; i++) {
    if (pc(S[i].p) === 3) pos.push(i);
    if (pc(S[i].Y ^ S[i].p) === 3) neg.push(i);
  }
  let s = 1,
    markers = [];
  if (!pos.length) {
  } else if (!neg.length) {
    s = 0;
    markers = [pos[0]];
  } else if (pos.length === 1) {
    markers = [neg[0]];
  } else if (neg.length === 1) {
    s = 0;
    markers = pos.slice(0, 2);
  } else if (neg.length <= pos.length) {
    s = 0;
    markers = [pos[0]];
  } else if (pos.length === 2) {
    markers = neg.slice(0, 2);
  } else {
    markers = [neg[0]];
  }
  let T = S.map(({ Y, p }, i) =>
    markers.includes(i) ? (s ? Y ^ p : p) : s ? p : Y ^ p,
  );
  let a = T.filter((x) => typ(x) === 1).length,
    b = T.filter((x) => typ(x) === 0).length;
  let ss =
    (a === 0 && b === 0) ||
    (a === 1 && b === 1) ||
    (a === 2 && b === 2) ||
    (a >= 3 && b === 1)
      ? 1
      : (a === 1 && b === 0) || (a === 2 && b === 1) || (a === 1 && b >= 2)
        ? 0
        : -1;
  if (ss !== s) throw Error("ambiguous baseline");
  if (a >= 3 && b >= 3) throw Error("baseline/random overlap");
  for (let i = 0; i < T.length; i++) {
    let t = T[i],
      f = pc(t) === 3 ? (typ(t) ? t : 31 ^ t) : ss ? t : 31 ^ t;
    if (t & ~S[i].Y || (f & S[i].Y) !== S[i].p) throw Error("baseline decoder");
  }
  if (
    T.reduce((z, t) => z + pc(t), 0) >
    2 * S.length + Math.min(pos.length, neg.length) + 2
  )
    throw Error("baseline size");
}
let baselineChecks = 0;
for (let a of samples)
  for (let b of samples) {
    baseline([a, b]);
    baselineChecks++;
  }
let P1 = samples.find((s) => pc(s.p) === 3),
  P0 = samples.find((s) => pc(s.Y ^ s.p) === 3),
  N = samples.find((s) => pc(s.Y) === 4 && pc(s.p) === 2);
for (let a = 0; a <= 100; a++)
  for (let b = 0; b <= 100; b++) {
    baseline([...Array(a).fill(P1), ...Array(b).fill(P0), ...Array(3).fill(N)]);
    baselineChecks++;
  }
let seed = 1234567;
function rnd(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % n;
}
for (let j = 0; j < 10000; j++) {
  baseline(
    Array.from({ length: 1 + rnd(40) }, () => samples[rnd(samples.length)]),
  );
  baselineChecks++;
}
const result = {
  samples: samples.length,
  projectionCounts,
  modes: modes.length,
  checks,
  maxRotSum,
  maxMix,
  minQExtra,
  maxMean,
  maxW,
  markerChecks,
  baselineChecks,
};
if (typeof text === "function") text(result);
else console.log(result);
