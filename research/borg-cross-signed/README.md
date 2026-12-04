# Grouped Borg hereditary cross-intersection and arbitrary signed-system theorem

All 14 local modules passed strict Lean 4.36.0, pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, in both the staged workspace and an isolated fresh source-only copy. Every fresh compiled object digest is byte-identical to the staged digest. No compiled object is included. The mathematical arguments were independently audited.

Terminal declarations:
* BorgCross.borg_conjectures: Borg 2012 Conjectures 3.1, 3.2, 3.5, exact all-parameter product and sum, actual attaining families.
* BorgSigned.borg_signed_2007_2009: arbitrary signed base families, every integer k>=2, exact EKR size inequality and literal strict iff with the exceptional binary equal-incidence maximum-star triple, including actual exceptional nonstar witness.

All terminal axiom reports list only propext, Classical.choice, Quot.sound. Actual finite set families and sets of signed pairs, literal tagged products, rational Walsh and product kernels, no unresolved theorem premise or numerical certificate. The mathematical notes retain their original provisional status text as historical checkpoints; this README and verification logs supersede it.

Primary attribution: the September 2026 Chvatal theorem of Chang/Liu/Liu and spectral proof of Ellis/Filmus/Friedgut are essential antecedents. The weak signed EKR inequality already follows from their weighted result (CLL Proposition 5.3 with Borg 2011 Lemma 4.3). This work is grouped consequence/extension and equality analysis, not a separate claim of resolving Chvatal itself. Bounded priority checks only; no first-solution claim.

Paper by Jaime Nistal, with AI-assisted research and formalization in OpenAI Codex disclosed in its verification paragraph.

Rebuild in a fresh directory with exact pinned Mathlib dependency libraries:
  python check-group.py --all --out NEW_EMPTY_OUTPUT --lean LEAN_BIN --packages PINNED_LAKE_PACKAGES
Default guard: 5.5 GiB starting available RAM, 4 GiB sustained live floor, 2.5 GiB RSS cap, 360s per module. A standard lake build in the pinned package is also possible. Source manifest and exact staged/fresh receipts are included.
