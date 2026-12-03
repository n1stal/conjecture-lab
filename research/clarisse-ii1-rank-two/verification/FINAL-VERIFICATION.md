# Final exact source verification, 3 December 2026

Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The exact dependency closure contains 114 proof/interface modules
(21 Clarisse modules plus 93 reused infrastructure/interface modules),
Solution.lean and an independent Challenge.lean, for 116 submitted Lean
sources. Every Lean source begins with the module header. No compiled
project objects or proof exports are distributed.

The complete mathematical proof first rebuilt 112 interface/proof
modules into a fresh directory, with only pinned dependency libraries
on its load path; this passed strict warnings-as-errors at 17:08:48 UTC.
The appended two exact spectral/dimensionwise modules and a new
seven-endpoint Solution wrapper were then compiled in the same fresh
proof directory, without any old project outputs, finishing at 17:09:28.
All seven selected endpoints depend exactly on propext, Classical.choice,
Quot.sound. The exact dated replay logs are below.

Challenge independently elaborates using only the pinned Mathlib
dependency directories, with exactly seven deliberate theorem sorries.
Every transitive local statement definition is duplicated byte-for-byte
in Statement.lean and Challenge.lean, and neither imports the proof.
On the first independent structural comparison the implicit A/B binder
order of the dimensionwise sharpness statement differed. Only that
Challenge binder layout was corrected to match the already verified
implementation; no proof source or mathematical assertion changed.
The normal unmodified lake comparator then passed structural declaration
and permitted-axiom checks for all seven endpoints and proceeded to
both the nanoda and Lean default isolated kernel launches. Both launches
were blocked by this environment's bwrap loopback NETLINK_ROUTE permission
restriction, before the verifiers ran. This is not full local Comparator
acceptance; authoritative hosted verification is still required.
No isolation is disabled by the package or its replay script.

The paper was compiled from its included TeX source using the cached
Tectonic bundle, PDF text checked for unresolved references, all eight
pages rendered and visually inspected. The original mathematical proof
underwent independent AI audit; the exact additional spectral and
dimensionwise arguments separately passed independent AI audit.
This is not human peer review or a priority guarantee.

## Selected endpoint declarations

- ClarisseK2.clarisse_schmidt_two_white_noise
- ClarisseK2.clarisse_sharpness
- ClarisseK2.one_copy_distillability_strict
- ClarisseK2.one_copy_equality_counterexample
- ClarisseK2.absolute_SN2_of_spectral_threshold
- ClarisseK2.abms_conjecture_one_chi_two
- ClarisseK2.clarisse_sharpness_each_dim

## Artifact hashes

c4029bfad50ed44497096ec23bb2007cc5a4af970800c77385f405c470ed4f86  Statement.lean
76c22b2bac55a8c5b1cdab3099566c165d8bdf3b5a6de5f2ffb10d723b931b79  Challenge.lean
076a5d5afaabcbb30b7029b40de94d3533061fb7ec8914190d2a554f24074b29  Solution.lean
a26dc4fca4bd3126f2464095975691722413a2bd9876f0c5206e8801223576be  comparator.json
6cb073b83d208db961478f753f63e320d40d6eb9d65e3783332a914c3abf30cf  formalization.yaml
c26b6d298d0796c2322d9d238d761e12fb220debeaa182d90f6f9d60053197f1  lakefile.toml
bdad34be15b61bc666a7a2a7589a99dc15a9d376a8c54b7eb18507cfc07fd95c  lake-manifest.json
f1080fa3f1a4ab5793aa06cdbf90831e979cf952370ece54bd5d82c2b97e4cff  paper/paper.tex
cad7b7b5cddc1c8ffc080493d1b0821ed924610f432715eb1f3f0ebe1f049ec1  paper/paper.pdf
8e5b8e31b813efd846e91d1d973da3db6d86964908bcc7dbf6927d612a5c7f86  verification/fresh-source-replay-20261203.log
51c61bc3bedfc8cf35aa4de4a39792953eb0a09794f2ef5ec2c9aa132f348272  verification/fresh-spectral-extension-replay-20261203.log
be40bd62295227739599b0278bebdcd0155b76fff666b234342f1033f1de6789  verification/challenge-only-seven-20261203.log
bff4bbf71a0b76d9282dc0a1855ec7b7cecca64f0405b2b83892d633496a7c31  verification/structural-comparator-local-20261203.log
0ed77f9c97eb75809b3cb24a19e258695705b34ffe9006d02915b7eb9232a6f8  verification/export-digests-20261203.txt
5a1828ff5f7bbe83450536bbc0a91d0b013dd7a3860a9b6d16ba998bc5f94eb2  verification/INDEPENDENT-MATHEMATICAL-AUDIT.md
a90e6b2db0f89673b82ad6d26aed22d8345afa02cb8f194c64cb2fd58f279f85  verification/INDEPENDENT-SPECTRAL-AUDIT.md
379fa7826bccb6531f3040bdf2112785a9bca45cf27849861956e8148fe85cbf  PROOF-MATHEMATICAL.md
2240dab9ed0ea176102a28f14e85b28f1ac5345de31f462025f66cbc25405d1d  PRIOR-ART.md
