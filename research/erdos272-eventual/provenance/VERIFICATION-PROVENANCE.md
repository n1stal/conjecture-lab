# Verification provenance and original-source lineage

The scheduled proof closure is exactly 114 modules, with 133 internal direct import edges, 104 boundary direct edges and 84 distinct cached boundary modules. All 24 scheduled official Mathlib source files are byte-identical to the pinned repository commit. The public dependency pins, exact source hashes and ordered closure appear in the root manifests.

The original licensed source archive had SHA-256 bfe9316cfde30c78037dc8dac50ea5fb0f35d742bbe8c24596114a4f75082e4f. Of 90 non-official source files, 84 ordinary leading comment headers changed and six files remained byte-identical. All proof bodies, imports, declarations, statements, licenses and credits were preserved. SOURCE-TRANSITIONS.tsv gives the original SHA-256, current SHA-256 and identical body SHA-256 for each non-official module. The actual upstream proof and definitions are credited in UPSTREAM-ATTRIBUTION.md. The historical source text variants are not part of this distribution.

A source candidate with SHA-256 def427bfcf2e5866baf00a953049b00318e24ee832386886439bcee847437662 was independently audited by two reviewers before the actual clean fresh replay. The candidate source and final compiled source files match byte for byte. The freshly compiled proof was independently audited twice, with all 114 source hashes and complete raw/log receipts verified, all 114 actual native main object hashes matched, and all 456 actual native companion artifact hashes matched. One full independent audit receipt has SHA-256 5240e0a6d2be313e558640c61a4acd2d376dcafac65027242648b2de167da03f. These are independent internal verification audits, not an assertion of external human peer review.

- Lean compiler binary SHA-256: db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00.
- Guard SHA-256: 256da0ab9ac376f8f23c35f3e57fbcdb61a6ec854bc8427e958f9ac5aea0237e.
- Full ordered fresh ledger SHA-256: 39ba66a28f38b6133aa5e9e37f8f79af58c06c074873025be186bd5cd06d41b6.
- Final SecondMaxAxiomAudit.olean SHA-256: 5fb5673ddb6b2f15c898604a4de886e4077cab9a6222cedb87ac8be4a1dcf982.
- Full fresh run summary SHA-256: f66faf1d95bb776941cddc7df3b9875adf2149328b1578e4d06fe9cf5ca2f6ff.
- Complete fresh raw-verification archival record SHA-256: 3aaae51fa0e4445827cb4443716da9d153de5942d45904eb1cf1d3116cc9437c; original archival manifest SHA-256 ce51d046f52ec3ed344626aee8c337ca7e77e71be2bbe81f18d91021283d1c41.

This public distribution omits unrelated historical administrative metadata from that archival record and regenerates its own MANIFEST.sha256 over exactly the shipped proof and receipt files. It preserves every compiled source, raw JSON record, full compiler log, ordered ledger, terminal axiom print, source hash table and unchanged compiler guard. The archived original/source hashes provide provenance, not the inclusion of any historical alternative source. No compiled caches are distributed.
