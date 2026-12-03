# Exact PPT distillation and dilution of arbitrary cross states

This package contains a mathematical paper, an exact independently audited proof, and a portable formal proof on actual finite complex quantum states.

For arbitrary finite nonnegative arrays αᵢ, βᵢ with ∑(αᵢ+βᵢ)=1, let

ρ = ∑ᵢ |ξᵢ⟩⟨ξᵢ|,   |ξᵢ⟩ = √αᵢ |f,i⟩ + √βᵢ |i,f⟩.

If at least one branch has αᵢβᵢ>0, there is a unique positive root S, with smaller nonnegative roots sᵢ, satisfying

S = ∑ᵢ sᵢ,   S sᵢ = (αᵢ−sᵢ)(βᵢ−sᵢ),   0≤sᵢ≤min(αᵢ,βᵢ).

The exact distillable entanglement under completely PPT-preserving CPTP maps is

D = ∑ᵢ [αᵢ ln(αᵢ/(αᵢ−sᵢ)) + βᵢ ln(βᵢ/(βᵢ−sᵢ))].

The exact vanishing-error entanglement cost under PPT maps and LOCC is

C = ∑ᵢ [(αᵢ+βᵢ)ln(αᵢ+βᵢ)−αᵢlnαᵢ−βᵢlnβᵢ].

Zero-probability terms vanish; both rates are zero for an entirely inactive profile. Both are uniform strong-converse thresholds. The dilution proof attains the rate by an explicit one-way LOCC scheme with complete actual local Kraus operators. D<C holds exactly when two or more distinct branches have αᵢβᵢ>0. All rates above are in nats; divide by ln2 for ebits.

## Formal scope

* Exact main declaration: `PlatypusPPT.General.Cross.cross_operational_complete`.
* Positive stationary root and uniqueness: `cross_root_formula`.
* Uniform strong-converse endpoints: `cross_distillable_strong_converse`, `cross_cost_strong_converse`.
* The literal state uses complex finite matrices and outer products; the tensor power uses actual basis words on both local registers.
* PPT maps use the standard Choi-positive CP and complex-linear trace-preserving predicates, plus CP of Bob partial-transpose conjugation. Distillation allows every such map. Dilution permits them in the converse and uses explicit complete one-way instruments in attainment.
* Approximate dilution uses the operational trace-distance characterization by the supremum of the absolute difference of acceptance probabilities over all effects, written as `TestClose`. This is not an approximate classical occupation metric.
* The formal theorem concerns arbitrary profiles, not just balanced, uniform, rank-two, or positive profiles. It is not an LOCC-distillable-entanglement formula, a zero-error dilution formula, or a solution to unrestricted spin alignment.

## Separate mathematics (not in Lean endpoint)

The paper also proves that the regularized Umegaki Rains value equals D; normalized PPT and separable relative entropies of entanglement equal N C at every tensor power. It classifies exactly when the single-copy Rains quantity equals D or C. These entropy assertions are independently mathematically audited but not claimed to be kernel verified. They are grouped companions to the same family, not separate solved conjecture entries.

The audited original mathematical manuscript, relative-entropy companion, Rains classification, and their independent receipts are included without altering the audited bytes. Some original note headers refer to the status before subsequent review and formalization; the present package's scope and verification status supersede those historical labels.

## Source and priority

Wang–Duan, PRL 119, 180506 (2017), arXiv:1606.09421v3, Prop. 2–3 and Eq. (11), obtained exact rates for the uniform two-branch balanced case, exact balanced rank-two cost and a strict distillation gap for nonuniform weights, and a strict gap in a restricted asymmetric interval. The balanced support certificate here is a direct generalization of theirs followed by a local-type compression. Their known results, and general Rains nonadditivity (arXiv:1605.00348), are not new claims here. The physical state also occurs in the platypus channel construction of Leditzky et al., arXiv:2202.08380v2. Targeted source searches found no matching full arbitrary-profile formulas, but this is not comprehensive priority certification.

The proof and formalization used substantial AI assistance. Independent AI mathematical audits are not external peer review.

## Reproduction

From the `lean/` directory, on Linux with the specified Lean/Mathlib version, run `lake update`, `lake exe cache get`, then `./replay.sh`. To reuse an existing pinned dependency cache without rebuilding dependencies, set `LEAN_BIN` to the Lean 4.36.0 executable and `LEAN_DEPS` to the colon-separated Mathlib dependency build directories only. The script compiles each exact source module in an empty temporary directory. It deliberately does not accept previous project objects. `FRESH_BUILD_DIR` optionally chooses a dedicated directory; resumptions of the same isolated replay require identical sources. `GUARD_MEMORY=1` enables the resource guard used in the verification environment. See `VERIFICATION.md` and the complete replay log.
