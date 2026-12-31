// Independent exact finite checks of bank, private wheel, and boundary criterion.
const pc = (n) => {
  let s = 0;
  while (n) {
    n &= n - 1;
    s++;
  }
  return s;
};
const ed = (g, i, j) => !!(g[i] & (1 << j));
function edge(g, i, j) {
  g[i] |= 1 << j;
  g[j] |= 1 << i;
}
function graph(n, k) {
  let g = Array(n).fill(0),
    j = 0;
  for (let a = 0; a < n; a++)
    for (let b = a + 1; b < n; b++) if (k & (1 << j++)) edge(g, a, b);
  return g;
}
function chord(g) {
  let left = (1 << g.length) - 1;
  while (left) {
    let found = false;
    for (let i = 0; i < g.length; i++)
      if (left & (1 << i)) {
        let nb = g[i] & left,
          ok = true;
        for (let j = 0; j < g.length && ok; j++)
          if (nb & (1 << j)) if ((nb & ~(1 << j) & ~g[j]) !== 0) ok = false;
        if (ok) {
          found = true;
          left ^= 1 << i;
          break;
        }
      }
    if (!found) return false;
  }
  return true;
}
function independent(g, T) {
  for (let i = 0; i < g.length; i++) if (T & (1 << i) && g[i] & T) return false;
  return true;
}
function J(g, T) {
  let h = Array(g.length).fill(0);
  for (let i = 0; i < g.length; i++)
    for (let j = i + 1; j < g.length; j++) {
      let a = !!(T & (1 << i)),
        b = !!(T & (1 << j));
      if ((a && b) || (a !== b && !ed(g, i, j)) || (!a && !b && ed(g, i, j)))
        edge(h, i, j);
    }
  return h;
}
function bank(g) {
  let n = g.length,
    h = Array(n + 5).fill(0);
  for (let i = 0; i < n; i++)
    for (let j = i + 1; j < n; j++) if (!ed(g, i, j)) edge(h, i, j);
  for (let i = 0; i < n; i++) for (let j = n; j < n + 5; j++) edge(h, i, j);
  for (let i = 0; i < 5; i++) edge(h, n + i, n + ((i + 1) % 5));
  return h;
}
function toggle(g, U) {
  let h = g.slice();
  for (let i = 0; i < g.length; i++) if (U & (1 << i)) h[i] ^= U & ~(1 << i);
  return h;
}
function wheel(g, b) {
  let n = g.length,
    h = g.concat(Array(5).fill(0));
  edge(h, b, n);
  for (let i = 0; i < 4; i++) {
    edge(h, n, n + 1 + i);
    edge(h, n + 1 + i, n + 1 + ((i + 1) % 4));
  }
  return h;
}
let count = {
  bankGraphs: 0,
  bankMasks: 0,
  wheelGraphs: 0,
  wheelMasks: 0,
  wheelFeasible: 0,
  wheelConverse: 0,
  boundaryCandidates: 0,
  boundaryVerified: 0,
};
function assert(c, msg) {
  if (!c) throw Error(msg);
}
for (let n = 1; n <= 5; n++)
  for (let k = 0; k < 1 << ((n * (n - 1)) / 2); k++) {
    let g = graph(n, k);
    for (let T = 0; T < 1 << n; T++)
      if (independent(g, T)) {
        count.boundaryCandidates++;
        let left = ((1 << n) - 1) ^ T,
          D = 0,
          h = g.map((v) => v & left);
        for (let i = 0; i < n; i++)
          if (left & (1 << i) && g[i] & T) D |= 1 << i;
        if (
          independent(g, D) &&
          chord(h.map((v, i) => (left & (1 << i) ? v : 0)))
        ) {
          let okay = true;
          for (let i = 0; i < n; i++)
            if (D & (1 << i)) {
              let nb = h[i];
              for (let j = 0; j < n; j++)
                if (nb & (1 << j)) if (nb & ~(1 << j) & ~h[j]) okay = false;
            }
          if (okay) {
            count.boundaryVerified++;
            assert(chord(J(g, T)), "boundary");
          }
        }
      }
    if (n > 4) continue;
    let a = bank(g),
      yes = false,
      yes2 = false;
    count.bankGraphs++;
    for (let T = 0; T < 1 << n; T++)
      if (independent(g, T) && chord(J(g, T))) {
        yes = true;
        let U = (((1 << n) - 1) ^ T) | (15 << n);
        assert(chord(toggle(a, U)), "bank canonical converse");
      }
    for (let U = 0; U < 1 << a.length; U++) {
      count.bankMasks++;
      if (chord(toggle(a, U))) {
        yes2 = true;
        let T = ((1 << n) - 1) & ~U;
        assert(independent(g, T) && chord(J(g, T)), "bank necessary");
      }
    }
    assert(yes === yes2, "bank equivalence");
    for (let b = 0; b < n; b++) {
      let h = wheel(g, b);
      count.wheelGraphs++;
      for (let T = 0; T < 1 << h.length; T++)
        if (independent(h, T)) {
          count.wheelMasks++;
          if (chord(J(h, T))) {
            count.wheelFeasible++;
            assert(!(T & (1 << b)) && !(T & h[b]), "wheel necessity");
          }
        }
      for (let T = 0; T < 1 << n; T++)
        if (
          independent(g, T) &&
          !(T & (1 << b)) &&
          !(T & g[b]) &&
          chord(J(g, T))
        ) {
          count.wheelConverse++;
          let TT = T | (1 << (n + 1)) | (1 << (n + 3));
          assert(independent(h, TT) && chord(J(h, TT)), "wheel converse");
        }
    }
  }
console.log(count);
