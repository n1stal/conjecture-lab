function mul(a, b) {
  let r = 0;
  while (b) {
    if (b & 1) r ^= a;
    b >>= 1;
    a <<= 1;
    if (a & 1024) a ^= 1033;
  }
  return r;
}
function pow(a, n) {
  let r = 1;
  while (n) {
    if (n & 1) r = mul(r, a);
    a = mul(a, a);
    n >>= 1;
  }
  return r;
}
function deg(a) {
  return 31 - Math.clz32(a);
}
function gcd(a, b) {
  while (b) {
    let c = a;
    while (c && deg(c) >= deg(b)) c ^= b << (deg(c) - deg(b));
    [a, b] = [b, c];
  }
  return a;
}
let w = 236,
  t = 12,
  abc = [1 ^ t, 1 ^ mul(w, t), 1 ^ mul(w ^ 1, t)];
const actual = {
  irreducible: [
    pow(2, 1024),
    gcd(pow(2, 32) ^ 2, 1033),
    gcd(pow(2, 4) ^ 2, 1033),
  ],
  omega: [mul(w, w), pow(w, 3)],
  abc,
  pows: abc.map((v) => [pow(v, 341), pow(v, 31), pow(v, 11)]),
  nonzero: t,
};
const expected = {
  irreducible: [2, 1, 1],
  omega: [237, 1],
  abc: [13, 216, 212],
  pows: [
    [1, 495, 621],
    [1, 495, 567],
    [1, 680, 1],
  ],
  nonzero: 12,
};
if (JSON.stringify(actual) !== JSON.stringify(expected))
  throw Error("field certificate changed");
text(actual);
