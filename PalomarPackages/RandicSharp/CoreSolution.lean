module
public import RandicGraph
public import RandicScalar

@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
universe u
variable {V : Type u} [fV : Fintype V] [oV : LinearOrder V]
variable (G : SimpleGraph V) [dAdj : DecidableRel G.Adj]
set_option linter.unusedSectionVars false

def matchings : Finset (Finset (V×V)) := by
  classical
  exact (edges G).powerset.filter (IsMatching G)

def matchingNumber : ℕ := (matchings G).sup Finset.card

theorem mem_matchings (M:Finset (V×V)) : M∈matchings G ↔ IsMatching G M := by
  classical
  unfold matchings
  simp only [mem_filter,mem_powerset]
  exact ⟨And.right,fun h=>⟨h.1,h⟩⟩

theorem matchingNumber_witness :
    ∃ M:Finset (V×V), IsMatching G M ∧ M.card=matchingNumber G := by
  have hne : (matchings G).Nonempty := ⟨∅,(mem_matchings G _).mpr ⟨empty_subset _,by simp⟩⟩
  obtain ⟨M,hM,hc⟩:=Finset.exists_mem_eq_sup (matchings G) hne Finset.card
  exact ⟨M,(mem_matchings G M).mp hM,hc.symm⟩

theorem matchingNumber_max {M:Finset (V×V)} (hM:IsMatching G M) : M.card≤matchingNumber G :=
  Finset.le_sup (f:=Finset.card) ((mem_matchings G _).mpr hM)

/-- Theorem 8's exact near-perfect lower bound extends to all finite
simple graphs, resolving the stronger assertion after Theorem 8. -/
theorem nearperfect_bound_all :
    (3/2:ℝ)*(matchingNumber G:ℝ)^(2/3:ℝ)-Real.sqrt ((matchingNumber G:ℝ)/2)≤randic G := by
  obtain ⟨M,hM,hk⟩:=matchingNumber_witness G
  by_cases hzero:M.card=0
  · rw [←hk,hzero]
    norm_num
    exact randic_nonneg G
  · have hkm:=card_le_card hM.1
    have hpos : 0<M.card := Nat.pos_of_ne_zero hzero
    have hm : 0<(edges G).card := hpos.trans_le hkm
    rw [←hk]
    exact scalar_nearperfect M.card (edges G).card (randic G) hpos hkm (split_bound G hM hm)

/-- The optimal global constant c=1 in the conjectured matching-number
bound holds for every finite simple graph, including graphs without
a near-perfect matching. -/
theorem sharp_bound_all :
    (matchingNumber G:ℝ)^(2/3:ℝ)≤randic G := by
  obtain ⟨M,hM,hk⟩:=matchingNumber_witness G
  by_cases hzero:M.card=0
  · rw [←hk,hzero]
    norm_num
    exact randic_nonneg G
  · have hkm:=card_le_card hM.1
    have hpos : 0<M.card := Nat.pos_of_ne_zero hzero
    have hm : 0<(edges G).card := hpos.trans_le hkm
    rw [←hk]
    exact scalar_sharp M.card (edges G).card (randic G) hpos hkm (split_bound G hM hm)
      (elementary_bound G) (elementary_matching_bound G hM)

/-- The complete graph on two vertices attains the sharp coefficient 1. -/
theorem sharpness_K2 :
    matchingNumber (⊤:SimpleGraph (Fin 2))=1 ∧ randic (⊤:SimpleGraph (Fin 2))=1 := by
  let H : SimpleGraph (Fin 2) := ⊤
  have hE : edges H = {(0,1)} := by decide
  have hM : IsMatching H {(0,1)} := by
    constructor
    · rw [hE]
    · intro e he f hf hn
      simp only [mem_singleton] at he hf
      exact False.elim (hn (he.trans hf.symm))
  have hlow:=matchingNumber_max H hM
  have hup : matchingNumber H ≤ 1 := by
    obtain ⟨M,hM',hc⟩:=matchingNumber_witness H
    rw [←hc]
    have h:=card_le_card hM'.1
    simpa [hE] using h
  have hx : H.degree 0=1 := by decide
  have hy : H.degree 1=1 := by decide
  change matchingNumber H=1 ∧ randic H=1
  refine ⟨le_antisymm hup (by simpa using hlow),?_⟩
  unfold randic
  rw [hE,sum_singleton]
  simp [weight,productWeight,hx,hy]

end
end AkbariRandic
#print axioms AkbariRandic.nearperfect_bound_all
#print axioms AkbariRandic.sharp_bound_all

#print axioms AkbariRandic.sharpness_K2
