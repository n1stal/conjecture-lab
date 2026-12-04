import DenseFCFinal
import UCSizeFinal

/-! Source-only literal density criterion and near-minimum half-frequency
neighbourhood, using the strict all-cardinality stability result. No full
Frankl claim is made. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight)
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem pure_miss_card (F:Family α) (J:Finset α) :
    miss J.powerset (pureCore F J)+(pureCore F J).card=2^J.card := by
  unfold miss
  rw [←Finset.card_powerset]
  exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : F∩J.powerset⊆J.powerset)

theorem dense_three_quarters_weight (F:Family α) (J:Finset α) (hF:UnionClosed F)
    (hden:3*2^J.card≤4*(F∩J.powerset).card) :
    J.card*F.card≤2*(∑A∈F,(A∩J).card) := by
  have hc:=pure_miss_card F J
  change 3*2^J.card≤4*(pureCore F J).card at hden
  exact dense_pure_cube_weight F J hF (by omega)

theorem dense_three_quarters_frankl (F:Family α) (J:Finset α) (hF:UnionClosed F)
    (hJ:J.Nonempty) (hden:3*2^J.card≤4*(F∩J.powerset).card) :
    ∃i∈J,F.card≤2*(F.filter (fun A=>i∈A)).card := by
  have hc:=pure_miss_card F J
  change 3*2^J.card≤4*(pureCore F J).card at hden
  exact dense_pure_cube_frankl F J hF hJ (by omega)

theorem canonical_contains_cube (J:Finset α) (x:α) (l:List α) (t:ℕ) :
    (J.erase x).powerset⊆UCSizeStability.canonical J x l t := by
  intro A ha
  have hs:=Finset.mem_powerset.mp ha
  have hnx:x∉A:=fun h=>(Finset.mem_erase.mp (hs h)).1 rfl
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr (hs.trans (Finset.erase_subset _ _)),?_⟩
  intro h
  obtain ⟨B,hB,he⟩:=Finset.mem_image.mp h
  exact hnx (he ▸ Finset.mem_insert_self _ _)

theorem cube_missing_le {F G:Family α} {J:Finset α}
    (h:(J.powerset:Family α)⊆G) :
    miss J.powerset (pureCore F J)≤(G\F).card := by
  unfold miss
  apply Finset.card_le_card
  intro A ha
  obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp ha
  exact Finset.mem_sdiff.mpr ⟨h hm,fun hA=>hn (Finset.mem_inter.mpr ⟨hA,hm⟩)⟩

/-- Exact near-optimal Frankl conclusion. U is a true minimum-weight
competitor of the same cardinality (same-ground minimality suffices).
The coefficient is the explicit universal stability constant from the
verified theorem. -/
theorem near_minimum_half_frequency (F U:Family α)
    (hF:UnionClosed F) (hn:∃A∈F,A.Nonempty) (hU:UnionClosed U)
    (hcard:U.card=F.card)
    (hmin:∀V:Family α,UnionClosed V→V.card=F.card→weight U≤weight V)
    (hbudget:4*UCSizeStability.shapeRate*(weight F-weight U)≤F.card) :
    ∃i:α,F.card≤2*degree F i := by
  classical
  obtain ⟨A,hAF,x,hxA⟩:=hn
  have hFne:F.Nonempty:=⟨A,hAF⟩
  by_cases hsmall:F.card≤2
  · have hdeg:0<degree F x:=Finset.card_pos.mpr ⟨A,Finset.mem_filter.mpr ⟨hAF,hxA⟩⟩
    exact ⟨x,by omega⟩
  obtain ⟨G,hG,hGc,hshape,hOpt,hDist⟩:=
    UCSizeStability.all_cardinality_linear_stability F hF hFne
  have hWeight:weight G=weight U:=le_antisymm (hOpt U hU hcard) (hmin G hG hGc)
  rw [hWeight] at hDist
  rcases hshape with hsingle|hshape
  · have he:=hsingle.1
    omega
  obtain ⟨J,i,l,hi,_,_,hcap,_,hGE⟩:=hshape
  let K:=J.erase i
  have hJ2:2≤J.card:=by
    by_contra h
    have h01:J.card=0∨J.card=1:=by omega
    rcases h01 with h0|h1
    · rw [h0,pow_zero] at hcap;omega
    · rw [h1,pow_one] at hcap;omega
  have hKne:K.Nonempty:=Finset.card_pos.mp (by
    change 0<(J.erase i).card
    rw [Finset.card_erase_of_mem hi]
    omega)
  have hKsub:K.powerset⊆G:=by
    rw [hGE]
    exact canonical_contains_cube J i l (2^J.card-F.card)
  have hmiss:=cube_missing_le (F:=F) hKsub
  have hdist:=distance_eq_double hGc.symm
  rw [hdist] at hDist
  have hMs:=missing_symm hGc
  rw [hMs] at hmiss
  have hhalf:2*2^K.card=2^J.card:=by
    change 2*2^(J.erase i).card=2^J.card
    rw [←Finset.card_erase_add_one hi,pow_succ,Nat.mul_comm]
  have hmul: 2*(2*(UCSizeStability.shapeRate*(weight F-weight U)))≤F.card:=by
    calc
      _=4*UCSizeStability.shapeRate*(weight F-weight U):=by ring
      _≤_:=hbudget
  have hden:4*miss K.powerset (pureCore F K)≤2^K.card:=by omega
  obtain ⟨j,_,hj⟩:=dense_pure_cube_frankl F K hF hKne hden
  exact ⟨j,hj⟩

#print axioms dense_three_quarters_weight
#print axioms dense_three_quarters_frankl
#print axioms near_minimum_half_frequency
end
end UCSizeStability.DenseFC
