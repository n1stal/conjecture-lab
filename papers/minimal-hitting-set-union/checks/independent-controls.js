// Independent literal replay, masks n<=7, arbitrary bad-witness possible sets.
let instances = 0,
  budgetCases = 0,
  feasibleCases = 0,
  thresholds = 0,
  kernelTests = 0,
  colourings = 0,
  chargeTests = 0,
  groupTrials = 0,
  pairs = 0,
  actualBound = 0,
  possibleBad = 0;
const pop = (x) => x.toString(2).replace(/0/g, "").length,
  low = (x) => x & -x;
function bin(n, k) {
  if (k < 0 || k > n) return 0n;
  let c = 1n;
  for (let i = 1; i <= k; i++) c = (c * BigInt(n - i + 1)) / BigInt(i);
  return c;
}
function feas(E, N, k) {
  const hits = [];
  for (let s = 0; s < 1 << N; s++)
    if (pop(s) <= k && E.every((e) => e & s)) hits.push(s);
  return hits;
}
function mins(feasible) {
  const set = new Set(feasible);
  return feasible.filter((s) => {
    for (let t = s; t; t &= t - 1) if (set.has(s ^ low(t))) return false;
    return true;
  });
}
function uni(arr) {
  return arr.reduce((a, b) => a | b, 0);
}
function check(E, N) {
  instances++;
  let rank = Math.max(1, ...E.map(pop));
  for (let k = 1; k <= N; k++) {
    budgetCases++;
    const ff = feas(E, N, k),
      ft = new Set(ff),
      U = uni(mins(ff));
    let G = E.slice();
    if (!ff.length) continue;
    feasibleCases++;
    for (let i = G.length - 1; i >= 0; i--) {
      let trial = G.filter((_, j) => j !== i);
      if (feas(trial, N, k).every((s) => ft.has(s))) G = trial;
    }
    let S = mins(feas(G, N, k));
    if (uni(S) !== U || BigInt(G.length) > bin(k + rank, rank))
      throw Error("kernel");
    for (let i = 0; i < G.length; i++) {
      let s = feas(
        G.filter((_, j) => j !== i),
        N,
        k,
      ).find((s) => !(s & G[i]));
      if (s === undefined) throw Error("cert");
      kernelTests++;
    }
    if (rank === 1) continue;
    const deg = Array.from(
      { length: N },
      (_, i) => G.filter((e) => (e >> i) & 1).length,
    );
    for (let d = 1; d <= Math.min(3, G.length + 1); d++) {
      thresholds++;
      let thin = 0;
      for (let i = 0; i < N; i++) if (deg[i] <= d) thin |= 1 << i;
      const fat = ((1 << N) - 1) ^ thin;
      let bad = 0,
        eligible = [];
      for (let x = 1; x < 1 << N; x *= 2)
        if (x & U & thin) {
          let choices = [];
          for (const s of S)
            if (s & x)
              for (const e of G)
                if ((s & e) === x) {
                  if (pop(e & thin) > 1) bad |= x;
                  else choices.push([e ^ x, s]);
                }
          if (choices.length) eligible.push([x, choices]);
        }
      possibleBad += pop(bad);
      // For every coloring, test ALL minimal transversals and explicit removal-charge.
      let freq = Array(N).fill(0);
      for (let black = thin; ; black = (black - 1) & thin) {
        colourings++;
        const white = thin ^ black,
          F = G.filter((e) => e & black && e & white),
          J = [...new Set(F.map((e) => e & ~black))],
          SF = mins(feas(F, N, k)),
          UF = uni(SF),
          UJ = uni(mins(feas(J, N, d * k)));
        for (let b = UF & bad; b; b &= b - 1) freq[Math.log2(low(b))]++;
        for (const s of SF) {
          let t = s & ~black;
          for (let e of J) if (!(e & t)) t |= low(e & white);
          if (pop(t) > d * k || !J.every((e) => e & t))
            throw Error("replacement");
          for (let z = t; z; z &= z - 1) {
            let bit = low(z);
            if (J.every((e) => e & (t ^ bit))) t ^= bit;
          }
          if (t & ~UJ) throw Error("minimal");
          for (let z = s & ~t; z; z &= z - 1) {
            let x = low(z),
              e = F.find((e) => (s & e) === x);
            if (e === undefined || !(t & e & white & ~s)) throw Error("charge");
            chargeTests++;
          }
        }
        if (pop(UF) > (1 + rank * d) * pop(UJ)) throw Error("union charge");
        if (!black) break;
      }
      for (let b = bad; b; b &= b - 1)
        if (2 * freq[Math.log2(low(b))] < 2 ** pop(thin)) throw Error("expect");
      // Group independently choosing base+private witness, including nested nonuniform bases.
      for (let trial = 0; trial < 3; trial++) {
        groupTrials++;
        let groups = new Map();
        for (let [x, C] of eligible) {
          let [D, s] = C[rand() % C.length];
          if (!groups.has(D)) groups.set(D, { D, s, L: 0 });
          groups.get(D).L |= x;
        }
        let A = Array.from(groups.values()),
          dummy = N;
        for (let a of A) {
          a.pad = new Set();
          for (let z = a.D; z; z &= z - 1) a.pad.add(Math.log2(low(z)));
          while (a.pad.size < rank - 1) a.pad.add(dummy++);
        }
        for (let a of A) {
          if ((a.s & a.L) !== a.L) throw Error("group");
          a.B = new Set();
          for (let z = a.s & fat; z; z &= z - 1) a.B.add(Math.log2(low(z)));
          for (let b of A)
            if (b !== a && ![...b.pad].some((x) => a.B.has(x))) {
              let x = [...b.pad].find((x) => !a.pad.has(x));
              if (x === undefined) throw Error("pad");
              a.B.add(x);
            }
          if (a.B.size > k - pop(a.L) || [...a.pad].some((x) => a.B.has(x)))
            throw Error("budget");
          for (let b of A)
            if (b !== a) {
              pairs++;
              if (![...b.pad].some((x) => a.B.has(x))) throw Error("cross");
            }
        }
        let den = 1n;
        for (let a of A) den *= bin(k - pop(a.L) + rank - 1, rank - 1);
        let num = 0n;
        for (let a of A) num += den / bin(k - pop(a.L) + rank - 1, rank - 1);
        if (num > den) throw Error("weighted");
        let best = 0n;
        for (let w = 1; w <= k; w++) {
          let b = BigInt(w) * bin(k - w + rank - 1, rank - 1);
          if (b > best) best = b;
        }
        if (BigInt(eligible.length) > best) throw Error("M");
        actualBound++;
      }
    }
  }
}
let seed = 891;
function rand() {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed >>> 8;
}
for (let n = 1; n <= 3; n++)
  for (let m = 0; m < 1 << ((1 << n) - 1); m++) {
    let e = [];
    for (let i = 1; i < 1 << n; i++) if ((m >> (i - 1)) & 1) e.push(i);
    check(e, n);
  }
for (let i = 0; i < 500; i++) {
  let n = 4 + (rand() % 4),
    r = 2 + (rand() % Math.min(4, n - 1)),
    e = [];
  for (let j = 1; j < 1 << n; j++)
    if (pop(j) <= r && rand() % 5 === 0) e.push(j);
  check(e, n);
}
text({
  instances,
  budgetCases,
  feasibleCases,
  thresholds,
  kernelTests,
  colourings,
  chargeTests,
  groupTrials,
  pairs,
  actualBound,
  possibleBad,
});
