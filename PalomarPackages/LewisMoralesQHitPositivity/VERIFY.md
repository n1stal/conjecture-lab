# Verification receipt

Lean v4.36.0; Mathlib pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

An independent source-only replay in a separate directory, without original proof oleans on the dependency path, passed all 21 modules listed in MODULES under `-DwarningAsError=true`. All source SHA-256 hashes matched exactly. The four printed theorem axiom sets contain only propext, Classical.choice, and Quot.sound. The separate Challenge contains only the intended placeholder proof. The selected theorem types and thirteen protected model definition types/values had identical normalized raw AST digests in Challenge and Solution, as checked by the separate audit. This is local mechanical verification, not an editorial review or claim of hosted registration.

Source manifest SHA256: 435aaec0a40a1814537be46c8462ca4a7ec9963d70b3a813d24a864f27411695

Raw AST SHA256 (both sides): 53d6d92a6205ad9c5d630dfe87d64b97461ba1910bd10388f244b7fb552fa63e

The independent replay logs are in audit-logs. The old Conjecture 6.3-only release remains unchanged.
