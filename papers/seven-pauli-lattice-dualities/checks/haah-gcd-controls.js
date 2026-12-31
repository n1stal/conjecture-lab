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
function poly(L, w) {
  let A = new Array(L + 1).fill(0),
    v = 1;
  for (let i = 0; i <= L; i++) {
    if ((i & L) == i) A[i] = v;
    v = mul(v, w);
  }
  A[0] ^= 1;
  return A;
}
function gcd(a, b) {
  while (b.length) {
    let c = a.slice(),
      inv = [0, 1, 3, 2][b.at(-1)];
    for (let j = c.length - 1; j >= b.length - 1; j--) {
      let x = mul(c[j], inv);
      if (x)
        for (let i = 0; i < b.length; i++)
          c[j - b.length + 1 + i] ^= mul(x, b[i]);
    }
    while (c.length && !c.at(-1)) c.pop();
    a = b;
    b = c;
  }
  return a;
}
let hits = [];
for (let L = 3; L <= 455; L += 2) {
  let bad = false;
  for (let q = 16; q <= L + 1; q *= 4) if (L % (q - 1) == 0) bad = true;
  if (bad) continue;
  let d = gcd(gcd(poly(L, 1), poly(L, 2)), poly(L, 3)).length - 1;
  if (d > 1) hits.push([L, d, 4 * d - 2]);
}
if (JSON.stringify(hits) !== "[[341,61,242],[455,49,194]]")
  throw Error("unexpected degree table");
text(hits);
