module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace FMP
noncomputable section
open Finset
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
def bernWeight (x:ℝ) (U P:Finset α):ℝ := x^(U.card-P.card)*(1-x)^P.card

theorem bern_nonneg (x:ℝ) (hx:0≤x) (hx':x≤1) (U P:Finset α) :
    0≤bernWeight x U P := by
  unfold bernWeight
  positivity

theorem bern_total (x:ℝ) (U:Finset α) :
    ∑ P∈U.powerset, bernWeight x U P = 1 := by
  simp only [bernWeight]
  rw [Finset.sum_powerset_apply_card (fun m=>x^(U.card-m)*(1-x)^m)]
  have h := add_pow (1-x) x U.card
  calc
    _ = ∑ m∈range (U.card+1),(1-x)^m*x^(U.card-m)*(U.card.choose m:ℝ) := by
      apply sum_congr rfl
      intro i hi
      rw [nsmul_eq_mul]
      ring
    _ = 1 := by rw [←h,show 1-x+x=1 by ring,one_pow]

theorem cylinder_weight (x:ℝ) (U S P:Finset α) (hS:S⊆U) (hP:P⊆S) :
    ∑ B∈U.powerset.filter (fun B=>B∩S=P),bernWeight x U B = bernWeight x S P := by
  let C:Finset (Finset α):=(U\S).powerset
  have hDis (B:Finset α) (hB:B∈C) : Disjoint P B := by
    rw [Finset.disjoint_left]
    intro a ha hab
    have hb:=Finset.mem_sdiff.mp ((mem_powerset.mp hB) hab)
    exact hb.2 (hP ha)
  have hIm : U.powerset.filter (fun B=>B∩S=P) = C.image (fun B=>P∪B) := by
    ext B
    constructor
    · intro hB
      obtain ⟨hB,h⟩:=mem_filter.mp hB
      refine mem_image.mpr ⟨B\S,mem_powerset.mpr ?_,?_⟩
      · intro a ha
        have ha':=mem_sdiff.mp ha
        exact mem_sdiff.mpr ⟨mem_powerset.mp hB ha'.1,ha'.2⟩
      · rw [←h]
        ext a
        simp
    · intro hB
      obtain ⟨D,hD,rfl⟩:=mem_image.mp hB
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_,?_⟩
      · apply union_subset (hP.trans hS)
        exact (mem_powerset.mp hD).trans sdiff_subset
      · ext a
        have ha : a∈P→a∈S:=fun h=>hP h
        have hd : a∈D→a∉S:=fun h=>(mem_sdiff.mp ((mem_powerset.mp hD) h)).2
        simp
        tauto
  rw [hIm]
  have hi : ∀ B∈C,∀ D∈C,P∪B=P∪D → B=D := by
    intro B hB D hD he
    have hP' : P⊆S:=hP
    ext a
    have hb:a∈B→a∉P:=fun hab=>(mem_sdiff.mp ((mem_powerset.mp hB) hab)).2 ∘ (fun h=>hP' h)
    have hd:a∈D→a∉P:=fun hab=>(mem_sdiff.mp ((mem_powerset.mp hD) hab)).2 ∘ (fun h=>hP' h)
    have hh: a∈P∪B ↔ a∈P∪D:=by rw [he]
    simp only [mem_union] at hh
    tauto
  rw [sum_image hi]
  have hCard : (U\S).card+S.card=U.card:=card_sdiff_add_card_eq_card hS
  have hPcard:=card_le_card hP
  have hfun : ∀ B∈C,bernWeight x U (P∪B)=bernWeight x S P*bernWeight x (U\S) B:=by
    intro B hB
    have hBcard:=card_le_card (mem_powerset.mp hB)
    rw [bernWeight,bernWeight,bernWeight,card_union_of_disjoint (hDis B hB)]
    rw [show U.card-(P.card+B.card)=(S.card-P.card)+((U\S).card-B.card) by omega,pow_add,pow_add]
    ring
  rw [sum_congr rfl hfun,←mul_sum]
  change bernWeight x S P * (∑ B∈(U\S).powerset,bernWeight x (U\S) B)=_
  rw [bern_total,mul_one]

theorem disjoint_cylinder_sum {ι:Type*} [DecidableEq ι] (I:Finset ι)
    (x:ℝ) (hx:0≤x) (hx':x≤1) (U:Finset α) (S P:ι→Finset α)
    (hS:∀i∈I,S i⊆U) (hP:∀i∈I,P i⊆S i)
    (hdis:∀ i∈I,∀j∈I,i≠j→∀B:Finset α,B⊆U→B∩S i=P i→B∩S j=P j→False) :
    ∑ i∈I,bernWeight x (S i) (P i)≤1 := by
  classical
  let E:ι→Finset (Finset α):=fun i=>U.powerset.filter (fun B=>B∩S i=P i)
  have hE : ∀ i∈I, E i⊆U.powerset:=fun i _=>filter_subset _ _
  have hpair : ∀ i∈I,∀j∈I,i≠j→Disjoint (E i) (E j) := by
    intro i hi j hj hne
    rw [disjoint_left]
    intro B hB hB'
    have h1:=mem_filter.mp hB
    have h2:=mem_filter.mp hB'
    exact hdis i hi j hj hne B (mem_powerset.mp h1.1) h1.2 h2.2
  have hsum : ∑ i∈I, bernWeight x (S i) (P i) =
      ∑ i∈I, ∑ B∈E i,bernWeight x U B := by
    apply sum_congr rfl
    intro i hi
    exact (cylinder_weight x U (S i) (P i) (hS i hi) (hP i hi)).symm
  rw [hsum,←Finset.sum_biUnion hpair]
  calc
    _ ≤ ∑ B∈U.powerset,bernWeight x U B := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro B hB
        obtain ⟨i,hi,hB⟩:=mem_biUnion.mp hB
        exact hE i hi hB
      · intro B _ _
        exact bern_nonneg x hx hx' U B
    _ = 1 := bern_total x U

#print axioms disjoint_cylinder_sum
end
end FMP
