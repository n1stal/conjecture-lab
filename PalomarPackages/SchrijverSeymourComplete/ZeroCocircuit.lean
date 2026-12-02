module
public import ZeroBase
public import Mathlib.Combinatorics.Matroid.Circuit
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- Conjecture 2.4 in the same paper, for all characteristic-zero representable matroids. -/
theorem zero_base_cocircuits (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    (hdiv:Fintype.card G∣M.eRank.toNat)
    (hcc:∀ C:Set E,M.IsCocircuit C→∃ B:Set E,M.IsBase B ∧ B⊆C) :
    ∃ B:Finset E,M.IsBase (B:Set E) ∧ ∑ e∈B,w e=0 := by
  classical
  obtain ⟨s,u,hu,huV⟩ := dual_representation M v h hV
  apply (mem_matroidBaseSums M w 0).mp
  by_contra h0
  let S := matroidBaseSums M w
  let H := weightStab S
  let q := QuotientAddGroup.mk' H
  have hproper : S.card < Fintype.card G := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun he=>h0 (show (0:G)∈S by rw [he]; exact Finset.mem_univ _)⟩
  have hdu := deficit_lt M✶ u w hu huV (by rw [dual_card_same M h.1 w]; exact hproper)
  have hst : weightStab (matroidBaseSums M✶ w)=H := by rw [dual_baseSums M h.1 w,stab_reflect]
  rw [hst] at hdu
  change ∑ j,fiberRank M✶ (q∘w) j < M✶.eRank.toNat+Fintype.card G at hdu
  have hind (j:G⧸H) : M✶.Indep {e:E|q (w e)=j} := by
    rw [Matroid.indep_iff_forall_subset_not_isCircuit (by rw [hu.1]; exact subset_univ _)]
    intro C hc hC
    obtain ⟨B,hB,hBC⟩ := hcc C hC
    let Bf:=B.toFinset
    have hBf : M.IsBase (Bf:Set E) := by simpa [Bf] using hB
    have hcB (e:E) (he:e∈Bf) : q (w e)=j := hc (hBC (by simpa [Bf] using he))
    have hcounts (l:G⧸H) : Fintype.card G∣fiberCount Bf (q∘w) l := by
      by_cases hl:l=j
      · have he : Bf.filter (fun e=>(q∘w) e=l)=Bf := by ext e; simp only [Finset.mem_filter]; exact ⟨And.left,fun h=>⟨h,(hcB e h).trans hl.symm⟩⟩
        unfold fiberCount; rw [he,base_card_rank M Bf hBf]; exact hdiv
      · have he : Bf.filter (fun e=>(q∘w) e=l)=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨heB,hel⟩ := Finset.mem_filter.mp he
          exact hl (hel.symm.trans (hcB e heB))
        unfold fiberCount
        rw [he,Finset.card_empty]
        exact dvd_zero _
    have hsum := fiber_div_weight_zero Bf w H hcounts
    have hmem : (∑ e∈Bf,w e)∈H := (QuotientAddGroup.eq_zero_iff _).mp hsum
    have hs : (∑ e∈Bf,w e)∈S := (mem_matroidBaseSums M w _).mpr ⟨Bf,hBf,rfl⟩
    exact h0 (((mem_weightStab S _).mp hmem 0).mpr (by simpa using hs))
  have he (j:G⧸H) : fiberRank M✶ (q∘w) j=fiberCount Finset.univ (q∘w) j := by
    unfold fiberRank fiberCount
    have hh := (hind j).eRk_eq_encard
    have hs : (↑(Finset.univ.filter (fun e=>(q∘w) e=j)):Set E)={e|q (w e)=j} := by ext; simp
    rw [←hs,Set.encard_coe_eq_coe_finsetCard] at hh
    change (M✶.eRk {e|q (w e)=j}).toNat = _
    rw [←hs]
    simpa only [ENat.toNat_natCast] using congrArg ENat.toNat hh
  simp_rw [he] at hdu
  rw [sum_fiberCount_univ,Finset.card_univ] at hdu
  have hr := M.eRank_add_eRank_dual
  rw [h.1,Set.encard_univ] at hr
  have hrf := congrArg ENat.toNat hr
  have hr1 : M.eRank ≠ ⊤ := by rw [←Matroid.eRk_ground]; exact finite_rank_ne_top M _
  have hr2 : M✶.eRank ≠ ⊤ := by rw [←Matroid.eRk_ground]; exact finite_rank_ne_top M✶ _
  rw [ENat.toNat_add hr1 hr2] at hrf
  simp at hrf
  have hsmall : M.eRank.toNat<Fintype.card G := by omega
  have hrank0 : M.eRank.toNat=0 := by
    obtain ⟨k,hk⟩:=hdiv
    by_cases hkk:k=0
    · simp [hk,hkk]
    have hh := Nat.mul_le_mul_left (Fintype.card G) (show 1≤k by omega)
    simp only [Nat.mul_one] at hh
    omega
  obtain ⟨B,hB⟩ := M.exists_isBase
  let Bf:=B.toFinset
  have hBf : M.IsBase (Bf:Set E) := by simpa [Bf] using hB
  have hB0 : Bf.card=0 := (base_card_rank M Bf hBf).trans hrank0
  have hBe : Bf=∅ := Finset.card_eq_zero.mp hB0
  exact h0 ((mem_matroidBaseSums M w _).mpr ⟨Bf,hBf,by simp [hBe]⟩)

#print axioms zero_base_cocircuits
end DeterminantalKneser
