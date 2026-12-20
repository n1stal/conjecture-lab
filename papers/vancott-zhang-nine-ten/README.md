# Nine-coin systems with nonorderly intermediate prefixes and the prefix patterns of ten-coin systems

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Witness dataset](minimal.json)

**Result.** Proves the full nine-coin necessity statement in Van Cott–Zhang Conjecture 5.2(2), [The change-making problem for six coin values and beyond](https://arxiv.org/abs/2303.00078). The result classifies the systems with precisely the first three and ninth prefixes orderly. Also gives the complete ten-coin sign-word classification (48 orderly, 55 nonorderly), with 47 the sharp uniform witness bound for the orderly words. This does not classify all orderly nine-coin systems. Earlier seven-coin obstruction and all-length construction from eleven on are credited separately; some ten-coin exclusions follow from those results or [Adamaszek–Adamaszek](https://arxiv.org/abs/0801.0120).

**Verification.** Three fresh independent AI reviewers checked the exact nine-coin theorem, and three independently checked the exact ten-coin classification. Unbounded exclusion checks were separately implemented using integer and rational linear arithmetic; the finite minima were independently enumerated with exact dynamic programming. The root reproduced 48 controls, 16 unbounded exclusions, independent integral-polyhedral shape exclusion, all 103 sign words and the exact census of 15,825 systems and 62 minima. A separate standard-library certificate independently checks the nine-coin shape via 128 residue-ladder profiles, with 745 logical nodes, 201 rejecting leaves, an intentional wrong conclusion, 144 genuine families and 287 nontrivial perturbations. No formal proof-assistant verification or human peer review is claimed. AI systems developed and checked the arguments under Jaime Nistal's direction. A fresh public literature/citation check on December 20, 2026 found no competing full nine/ten result; this is not absolute priority assurance.

Run from this directory (do not use Python -O):

```sh
python3 verify.py minimal.json    # system libz3.so.4
python3 nine_isl.py               # system libisl.so.23, GMP-backed
python3 appendix.py               # optional: Z3 executable on PATH
python3 nine-independent.py        # stdlib only, exact arithmetic
node finite.js minimal.json        # standard Node.js
```

The finite census is only a check on the minima, not the unbounded exclusions. A timeout or unknown solver result is not a pass. Exact release hashes are in SHA256SUMS.
