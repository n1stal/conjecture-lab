function assert(x, m) {
  if (!x) throw Error(m);
}
function pc(x) {
  let c = 0;
  while (x) {
    x &= x - 1;
    c++;
  }
  return c;
}
let lists = 0,
  subsets = 0,
  pchecks = 0;
for (let n = 4; n <= 7; n++) {
  let all = (1 << n) - 1,
    AB = [],
    CC = [];
  for (let x = 0; x <= all; x++) {
    if (pc(x) >= 3) AB.push(x);
    if (pc(x) >= 4) CC.push(x);
  }
  for (let A of AB)
    for (let B of AB)
      for (let C of CC) {
        let ok = false;
        for (let S = C; S; S = (S - 1) & C)
          if (pc(S) === 2) {
            subsets++;
            if (pc(A & ~S) >= 2 && pc(B & ~S) >= 2) {
              ok = true;
              break;
            }
          }
        assert(ok, "list");
        lists++;
      }
}
for (let i = 3; i <= 10000; i++) {
  let p = BigInt(i),
    D = p * (p - 1n),
    eta = 100n * p ** 3n,
    eps = 1000000n * p ** 10n;
  assert(
    2n * p * (eps * (2n * D + 1n) + 2n * eta) <= 2n * eta * eps,
    "endpoint",
  );
  assert(p * (eps * D + eta) <= eta * eps, "middle");
  assert(40024n * p ** 9n < eps, "marked");
  assert(3n * p - 3n < p * p - p + 1n, "plane");
  assert(eta > p * (p + 1n), "block mass");
  pchecks++;
}
console.log({ lists, subsets, pchecks });
