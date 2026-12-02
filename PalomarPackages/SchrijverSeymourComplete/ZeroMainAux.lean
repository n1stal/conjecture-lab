module
public import ZeroWeight
public import Mathlib.Data.ZMod.Basic
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

theorem zero_base_aux (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    {s:ℕ} (u:E→Fin s→K) (hu:MatrixRepresents M✶ u) (huV:span K (range u)=⊤)
    (hmod:∀ A:Finset E,∃ B:Finset E,M.IsBase (B:Set E) ∧ Fintype.card G∣(B∩A).card)
    (hRado:∀ a:G⧸weightStab (matroidBaseSums M w)→ℕ,
      (∑ j,a j)=M.eRank.toNat →
      (∀ I:Finset (G⧸weightStab (matroidBaseSums M w)),
        ∑ j∈I,a j ≤ unionRank M ((QuotientAddGroup.mk' (weightStab (matroidBaseSums M w))) ∘ w) I) →
      ∃ B:Finset E,M.IsBase (B:Set E) ∧ ∀ j,
        fiberCount B ((QuotientAddGroup.mk' (weightStab (matroidBaseSums M w))) ∘ w) j=a j) :
    0∈matroidBaseSums M w := by
  classical
  by_contra h0
  let S := matroidBaseSums M w
  let H := weightStab S
  let q := QuotientAddGroup.mk' H
  have hproper : S.card < Fintype.card G := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun he=>h0 (show (0:G)∈S by rw [he]; exact Finset.mem_univ _)⟩
  have hd := deficit_lt M v w h hV hproper
  have hdu := deficit_lt M✶ u w hu huV (by rw [dual_card_same M h.1 w]; exact hproper)
  have hst : weightStab (matroidBaseSums M✶ w)=H := by rw [dual_baseSums M h.1 w,stab_reflect]
  rw [hst] at hdu
  change ∑ j,fiberRank M (q∘w) j < M.eRank.toNat+Fintype.card G at hd
  change ∑ j,fiberRank M✶ (q∘w) j < M✶.eRank.toNat+Fintype.card G at hdu
  obtain ⟨a,ha,hat,haH⟩ := residue_counts M h.1 (q∘w) (Fintype.card G) Fintype.card_pos hd hdu hmod
  obtain ⟨B,hB,hBc⟩ := hRado a hat haH
  have hsum := fiber_div_weight_zero B w H (fun j=>by rw [hBc j]; exact ha j)
  have hmem : (∑ e∈B,w e)∈H := (QuotientAddGroup.eq_zero_iff _).mp hsum
  have hs : (∑ e∈B,w e)∈S := (mem_matroidBaseSums M w _).mpr ⟨B,hB,rfl⟩
  have hz : 0∈S := ((mem_weightStab S _).mp hmem 0).mpr (by simpa using hs)
  exact h0 hz

end DeterminantalKneser
