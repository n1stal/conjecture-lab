# Actual FormalConjectures dependency slice (private, not compiled)

Upstream: google-deepmind/formal-conjectures, immutable commit
`9eff2f0c9a99a20a3509096edee655025c1c44f1`.
Source license: Apache 2.0. Original AP Basic file is byte-identical.
Original problem file is reduced to the two **unchanged actual definitions**
`Erdos272.IsArithInterSet` and `Erdos272.maxArithInterCard`. The unrelated
stub declarations are omitted; import aggregate replaced by the exact
original AP library and independently authored Mathlib import list.
Modification notice appears in the sliced file; the upstream copyright
notices and license are retained. Original problem file, AP library and
license are separately stored as reference bytes in `fc-reference-apache`.

Original file hashes:
- Problem 272: `0cb0ce577a44238bf48789de396bba72ce5ffedef6a3572a4a233561a3596418`
- AP Basic: `62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3`
- LICENSE: `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`

Upstream commit uses Lean4.33.1 and Mathlib0df444... . The planned **private**
compatibility check uses already installed Lean4.36.0 and immutable cached
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Static recursive import
dependency analysis of the curated imports indicates only 5 missing Mathlib
objects (listed in order in the build script). These are original public
Mathlib source files, already checked out; compile to separate object
directory to avoid touching any other worker cache.

No compiler invoked. Formal elaboration compatibility remains unverified.
