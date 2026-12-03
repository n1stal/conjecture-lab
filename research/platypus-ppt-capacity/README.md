# Exact adaptive PPT-preserving-assisted quantum capacity of general platypus channels

See [the mathematical paper](paper/paper.pdf) and its LaTeX source,
[formal verification and literal scope](VERIFICATION.md), and
the 38-module [Lean source](lean/). The main theorem is verified
in the physical finite-dimensional adaptive PPT-preserving model.

For any nonnegative normalized finite q, the unique λ in
(0,max q) determines T=Σ(q_i−λ)_+ by

    ln(1+λ/T) = Σ_{q_i>λ} q_i ln(q_i/λ).

The exact assisted capacity and strong-converse threshold are
ln(1+λ/T)/ln2. This is not the unassisted capacity or a
nonuniform zero-error formula. Uniform profiles have an exact
finite-block formula; their known two-label resource is credited
to Wang–Duan. The unrestricted spin-alignment problem remains open.

The independently audited proof is preserved byte-for-byte in
MATHEMATICAL-PROOF-AUDITED.md and INDEPENDENT-AUDIT.md.
The paper groups the new all-profile result with the earlier
uniform finite-block proof and clearly labels the mathematical-only
comparison and profile-order consequences. The fresh source-only
replay passed all 38 modules with standard three axioms.
