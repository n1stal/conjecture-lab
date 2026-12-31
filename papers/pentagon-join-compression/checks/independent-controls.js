// Independent literal check from published Table 3 and author patches, integer modes.
const n = 5,
  MASK = 31,
  pop = (x) => x.toString(2).replace(/0/g, "").length,
  rot = (x, k) => ((x << k) | (x >> (5 - k))) & 31,
  rev = (x) =>
    Array.from({ length: 5 }, (_, i) => ((x >> i) & 1) << (4 - i)).reduce(
      (a, b) => a | b,
      0,
    ),
  C = [
    ...new Set(
      Array.from({ length: 5 }, (_, i) => [rot(9, i), rot(7, i)]).flat(),
    ),
  ],
  Ts = Array.from({ length: 32 }, (_, i) => i).filter((x) => pop(x) <= 3);
const source = new Map();
for (const [x, y] of [
  [0, 17],
  [1, 20],
  [2, 19],
  [4, 21],
  [3, 18],
  [5, 18],
  [9, 28],
  [17, 10],
  [6, 7],
  [10, 10],
]) {
  source.set(x, y);
  source.set(rev(x), rev(y));
}
const missing = [];
let projected = Array.from({ length: 6 }, () => 0),
  samples = [];
for (let Y = 0; Y < 32; Y++)
  for (let p of new Set(C.map((f) => f & Y))) {
    projected[pop(Y)]++;
    samples.push([Y, p]);
    if (
      C.filter((x) => x !== 14).some((x) => (x & Y) === p) &&
      ![...source].some(([T, f]) => (T & Y) === T && (f & Y) === p)
    )
      missing.push([Y, p]);
  }
const M = new Map(source);
for (const T of Ts) if (pop(T) === 3) M.set(T, [13, 22].includes(T) ? 10 : 14);
const triples = Ts.filter((T) => pop(T) === 3),
  isConsecutive = (T) =>
    Array.from({ length: 5 }, (_, i) => rot(7, i)).includes(T);
const modes = [];
for (let i = 0; i < 5; i++)
  modes.push([180, (T) => rot(M.get(rot(T, i)), (5 - i) % 5)]);
for (let D of triples)
  for (let f of C) {
    const baseline = isConsecutive(D) ? (T) => MASK ^ T : (T) => T;
    modes.push([1, (T) => (T === D ? f : baseline(T))]);
  }
let qtests = 0,
  modeReconstructs = 0,
  maxRot = 0,
  maxMeanNumer = 0,
  minSurplus = Infinity,
  marker = 0,
  maxMeanRatio = 0;
for (const [Y, s] of samples) {
  let q = Array(32).fill(0),
    p = Array(32).fill(0),
    rotSum = 0;
  for (let i = 0; i < modes.length; i++) {
    let [w, d] = modes[i],
      good = [];
    for (let T of Ts) {
      qtests++;
      if ((T & Y) === T && (d(T) & Y) === s) {
        q[T] += w;
        good.push(T);
      }
    }
    if (!good.length) throw Error("mode failure");
    good.sort((a, b) => pop(a) - pop(b) || a - b);
    p[good[0]] += w;
    if (i < 5) rotSum += pop(good[0]);
    modeReconstructs++;
  }
  if (rotSum > 9) throw Error("rot sum");
  maxRot = Math.max(maxRot, rotSum);
  const W = q.map((v, i) => 3999 * p[i] + v),
    tot = W.reduce((a, b) => a + b, 0),
    mean = W.reduce((a, b, i) => a + b * pop(i), 0);
  if (mean * 100 >= 194 * tot) throw Error("mean");
  maxMeanRatio = Math.max(maxMeanRatio, mean / tot);
  if (!W.every((w, i) => w <= 4000 * q[i])) throw Error("weight domination");
  if (pop(Y) >= 3) {
    if (tot < 4000001) throw Error("surplus");
    minSurplus = Math.min(minSurplus, tot - 4000000);
  }
  for (let T of triples)
    if ((Y & T) === T && ((s & T) === T || (s & T) === 0)) {
      if (5000000 * W[T] < tot) throw Error("marker");
      if (isConsecutive(T) !== ((s & T) === T)) throw Error("type");
      marker++;
    }
}
let reserveCases = 0;
function rule(a, b) {
  if (
    (a === 0 && b === 0) ||
    (a === 1 && b === 1) ||
    (a === 2 && b === 2) ||
    (a >= 3 && b === 1)
  )
    return 1;
  if ((a === 1 && b === 0) || (a === 2 && b === 1) || (a === 1 && b >= 2))
    return 0;
  return -1;
}
for (let a = 0; a <= 1000; a++)
  for (let b = 0; b <= 1000; b++) {
    let sign, markers;
    if (a === 0) {
      sign = 1;
      markers = 0;
    } else if (b === 0) {
      sign = 0;
      markers = 1;
    } else if (a === 1) {
      sign = 1;
      markers = 1;
    } else if (b === 1) {
      sign = 0;
      markers = 2;
    } else if (b <= a) {
      sign = 0;
      markers = 1;
    } else if (a === 2) {
      sign = 1;
      markers = 2;
    } else {
      sign = 1;
      markers = 1;
    }
    let A = sign ? a : markers,
      B = sign ? markers : b;
    if (
      markers > (sign ? b : a) ||
      rule(A, B) !== sign ||
      A + B > Math.min(a, b) + 2 ||
      (A >= 3 && B >= 3)
    )
      throw Error("reserve count");
    reserveCases++;
  }
// Every local homogeneous triple decoder is exactly consistent with all words having that trace.
let tripleChecks = 0;
for (let D of triples)
  for (let f of C) {
    if ((f & D) === D || !(f & D)) {
      let out = isConsecutive(D) ? D : MASK ^ D;
      if (f !== out) throw Error("triple does not force full word");
      tripleChecks++;
    }
  }
text({
  C: C.sort((a, b) => a - b),
  projected,
  sourceMissing: missing,
  qtests,
  modeReconstructs,
  maxRot,
  maxMeanRatio,
  minSurplus,
  marker,
  reserveCases,
  tripleChecks,
});
if (JSON.stringify(missing) !== "[[13,8],[22,2]]")
  throw Error("unexpected missing source-table pairs");
