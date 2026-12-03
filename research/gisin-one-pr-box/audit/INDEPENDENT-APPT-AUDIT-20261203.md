# Independent mathematical/source audit: PASS
Scope: exact candidate PROOF.md SHA256 5b23a7cbb3dcd3cfeff9486403dc76267067253dff1f7fdbd4afccc6b717ea7f. Audit feedback from independent APPT worker, received December 3, 2026. This is not a Lean replay or human peer review.

- Checked full deterministic local single-box wiring: arbitrary Boolean input/output maps, one box outcome pair equally likely, marginals 0,1/2,1, and each joint event positive only at least 1/2. Antipodal output reversal uses a representative local setting, not a restriction on independent free inputs.
- Reconstructed C8 graph order for all eight active party types; sign reversal is translation by four. Checked integer displacement invariance for any four-edge closed walk, including repeated vertices; adjacent-column one-vertex replacements preserve edges and displacement, and antipodal reverse gives the opposite displacement.
- Checked monotonicity from zero directed mismatch, end-pole matching, exact balanced active branch, Bell bound factor2, both diagonals per row/column, and end coefficient 2J.
- Checked actual Schmidt Born formula, rational q^i coordinates, normalization, exact Hardy recurrence, antipodal row mirror, stereographic half-circle spacing and geometric tail estimate. All hypotheses and endpoints correct, no continuum/measure loophole. Full all-parameter theorem, not a numerical case.
- Primary source Gisin quant-ph/0702021v2 lines145–155 directly asks Q2. Rosset, Bancal and Gisin arXiv:1404.1306v1 introduction still explicitly lists medium-entangled case open. Renner–Quintino 2207.12457v2 and Tang et al. 2610.32319v1 cite prior insufficiency only for weak/selected states; no whole prior result found on targeted primary review.
- Independently checked grouped companion SINGLE-PR-CONTENT.md: NS upper F≤1/2 by a column telescope and nonnegative bad probabilities, onePR F≤0, quantum F→(1-s)/2; convex weight λ≤s for a fixed pre-input mixture; known exact local content included. No input-dependent average-cost claim.

Final exact Lean endpoint/source fidelity and fresh source-only replay remain separate required gates.
