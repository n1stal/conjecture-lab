import DenseFCArithmetic
import UCSizeCanonical

/-! Source-only relative rising proof. The actual disjoint intervals need not
cover the cube; every noninitial point is paid by a missing pure configuration
row. No density assumption on the exterior fibre. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset Hered FalgasRavry
open EcclesDimensionFree (weight IsLower)
open EcclesDimensionFree.Elem (W)
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem tracked_on {D:Family α} {J:Finset α} (hD:support D J)
    (l:List α) (hl:∀i∈l,i∈J) {A:Finset α} (hA:A∈D) :
    tracked D l A⊆J := by
  induction l with
  | nil => exact hD _ hA
  | cons i l ih =>
    have hi:i∈J:=hl i List.mem_cons_self
    have ht:=ih (fun j hj=>hl j (List.mem_cons_of_mem _ hj))
    change rise (D.image (tracked D l)) i (tracked D l A)⊆J
    unfold rise
    split
    · exact ht
    · exact Finset.insert_subset_iff.mpr ⟨hi,ht⟩

theorem relative_up {D:Family α} {J:Finset α} (hD:support D J) :
    UpperOn J (imageAt D J.toList) := by
  refine ⟨?_,?_⟩
  · intro T hT
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hT
    exact tracked_on hD J.toList (fun i hi=>by simpa using hi) hA
  · intro X hX Y hXY hY
    have hh (Z:Finset α) (hZ:Z⊆J) : X∪Z∈imageAt D J.toList := by
      induction Z using Finset.induction_on with
      | empty => simpa using hX
      | @insert i Z hi ih =>
        rw [Finset.union_insert]
        have hiJ:i∈J:=hZ (Finset.mem_insert_self _ _)
        have hZJ:Z⊆J:=(Finset.subset_insert _ _).trans hZ
        exact final_up_at D _ (by simpa using hiJ) _ (ih hZJ)
    simpa only [Finset.union_eq_right.mpr hXY] using hh Y hY

def relativeWidth (D:Family α) (J A:Finset α) : ℕ :=
  (tracked D J.toList A).card-A.card

def shifted (D:Family α) (J:Finset α) : Family α :=
  D.filter (fun A=>0<relativeWidth D J A)

def movedBox (D:Family α) (J A:Finset α) : Family α :=
  (Finset.Icc A (tracked D J.toList A)).erase A

theorem movedBox_card (D:Family α) (J A:Finset α) :
    (movedBox D J A).card=2^(relativeWidth D J A)-1 := by
  unfold movedBox relativeWidth
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨Subset.rfl,tracked_extends D _ A⟩),
    Finset.card_Icc_finset (tracked_extends D _ A)]

theorem movedBox_missing {D C:Family α} {J:Finset α} (hD:UnionClosed D)
    (hDs:support D J) (hab:unionsInto D C D) {A:Finset α} (hA:A∈D) :
    movedBox D J A⊆J.powerset\C := by
  intro X hX
  obtain ⟨hne,hI⟩:=Finset.mem_erase.mp hX
  obtain ⟨hAX,hXtop⟩:=Finset.mem_Icc.mp hI
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr
    (hXtop.trans (tracked_on hDs _ (fun i hi=>by simpa using hi) hA)),?_⟩
  intro hXC
  have hXD:X∈D := by simpa only [Finset.union_eq_right.mpr hAX] using hab A hA X hXC
  exact hne (Finset.Subset.antisymm (tracked_reflects hD hA hXD J.toList hXtop) hAX)

theorem box_budget {D C:Family α} {J:Finset α} (hD:UnionClosed D)
    (hDs:support D J) (hab:unionsInto D C D) :
    (∑A∈D,(2^(relativeWidth D J A)-1))≤miss J.powerset C := by
  classical
  let boxes:=movedBox D J
  have hd:(↑D:Set (Finset α)).PairwiseDisjoint boxes := by
    intro A ha B hb hne
    apply Finset.disjoint_left.mpr
    intro X hXA hXB
    exact Finset.disjoint_left.mp (intervals_disjoint hD J.toList ha hb hne)
      ((Finset.mem_erase.mp hXA).2) ((Finset.mem_erase.mp hXB).2)
  have hsub:D.biUnion boxes⊆J.powerset\C := by
    intro X h
    obtain ⟨A,hA,hXA⟩:=Finset.mem_biUnion.mp h
    exact movedBox_missing hD hDs hab hA hXA
  calc
    (∑A∈D,(2^(relativeWidth D J A)-1))=∑A∈D,(boxes A).card:=by
      apply Finset.sum_congr rfl
      intro A _
      exact (movedBox_card D J A).symm
    _=(D.biUnion boxes).card:=(Finset.card_biUnion hd).symm
    _≤miss J.powerset C:=Finset.card_le_card hsub

theorem shifted_top_missing {D C:Family α} {J:Finset α} (hD:UnionClosed D)
    (hDs:support D J) (hab:unionsInto D C D) :
    (shifted D J).card≤miss (imageAt D J.toList) C := by
  classical
  let V:=shifted D J
  have hVD:V⊆D:=Finset.filter_subset _ _
  have hsub:V.image (tracked D J.toList)⊆imageAt D J.toList\C := by
    intro X hX
    obtain ⟨A,ha,rfl⟩:=Finset.mem_image.mp hX
    obtain ⟨hAD,hpos⟩:=Finset.mem_filter.mp ha
    have hne:tracked D J.toList A≠A := by
      intro he
      unfold relativeWidth at hpos
      rw [he,Nat.sub_self] at hpos
      omega
    have htop:tracked D J.toList A∈movedBox D J A :=
      Finset.mem_erase.mpr ⟨hne,Finset.mem_Icc.mpr ⟨tracked_extends D _ A,Subset.rfl⟩⟩
    exact Finset.mem_sdiff.mpr ⟨original_into _ hAD,
      (Finset.mem_sdiff.mp (movedBox_missing hD hDs hab hAD htop)).2⟩
  change V.card≤miss (imageAt D J.toList) C
  rw [←Finset.card_image_of_injOn (show Set.InjOn (tracked D J.toList) (↑V:Set (Finset α)) from
    fun A hA B hB he=>tracked_injOn hD _ (hVD hA) (hVD hB) he)]
  exact Finset.card_le_card hsub

theorem shifted_budget {D C:Family α} {J:Finset α} (hD:UnionClosed D)
    (hDs:support D J) (hC:UnionClosed C) (hab:unionsInto D C D)
    (hden:4*miss J.powerset C≤2^J.card) :
    2*(shifted D J).card≤D.card := by
  have hUcard:(imageAt D J.toList).card=D.card :=
    Finset.card_image_of_injOn (tracked_injOn hD _)
  have hfair:=fair_union_bound J (imageAt D J.toList) C C C (relative_up hDs) hC
  rw [hUcard] at hfair
  have hmul : 2^J.card*(2*miss (imageAt D J.toList) C)≤2^J.card*D.card := by
    calc
      _=2*(2^J.card*miss (imageAt D J.toList) C):=by ring
      _≤2*(D.card*(miss J.powerset C+miss J.powerset C)):=Nat.mul_le_mul_left _ hfair
      _=D.card*(4*miss J.powerset C):=by ring
      _≤D.card*2^J.card:=Nat.mul_le_mul_left _ hden
      _=_:=Nat.mul_comm _ _
  have hm:=Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)
  exact (Nat.mul_le_mul_left 2 (shifted_top_missing hD hDs hab)).trans hm

theorem rising_weight {D:Family α} (hD:UnionClosed D) (J:Finset α) :
    weight (imageAt D J.toList)=weight D+∑A∈D,relativeWidth D J A := by
  unfold imageAt weight
  rw [Finset.sum_image (fun A hA B hB he=>tracked_injOn hD _ hA hB he),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hc:=Finset.card_le_card (tracked_extends D J.toList A)
  unfold relativeWidth
  omega

/-- Relative reflection of the actual upset, not ambient complement of
coordinates outside J. -/
def reflected (J:Finset α) (U:Family α) : Family α :=
  U.image (fun A=>J\A)

theorem reflected_lower {J:Finset α} {U:Family α} (hU:UpperOn J U) :
    IsLower (reflected J U) := by
  intro X hX Y hYX
  obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hX
  have hAJ:A⊆J:=hU.1 _ hA
  have hAY:A⊆J\Y := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hAJ hi,fun h => (Finset.mem_sdiff.mp (hYX h)).2 hi⟩
  have hB:J\Y∈U:=hU.2 _ hA _ hAY Finset.sdiff_subset
  have hYs:Y⊆J:=hYX.trans Finset.sdiff_subset
  exact Finset.mem_image.mpr ⟨J\Y,hB,reflect_twice hYs⟩

theorem reflected_card_weight {J:Finset α} {U:Family α} (hU:support U J) :
    (reflected J U).card=U.card ∧
      weight U+weight (reflected J U)=J.card*U.card := by
  classical
  have hinj:Set.InjOn (fun A:Finset α=>J\A) (↑U:Set (Finset α)) := by
    intro A hA B hB he
    have h:=congrArg (fun T:Finset α=>J\T) he
    simpa only [reflect_twice (hU _ hA),reflect_twice (hU _ hB)] using h
  refine ⟨Finset.card_image_of_injOn hinj,?_⟩
  unfold reflected weight
  rw [Finset.sum_image (fun A hA B hB he=>hinj hA hB he),←Finset.sum_add_distrib]
  calc
    _=∑_A∈U,J.card:=by
      apply Finset.sum_congr rfl
      intro A hA
      have he:=Finset.card_sdiff_add_card_eq_card (hU A hA)
      omega
    _=_:=by simp [Nat.nsmul_eq_mul,Nat.mul_comm]

theorem lower_weight_bound {D:Family α} (hD:IsLower D) :
    weight D≤W D.card := by
  have h:=weight_add_deficit hD
  omega

theorem reflected_weight_bound {D:Family α} {J:Finset α}
    (hD:UnionClosed D) (hS:support D J) :
    J.card*D.card≤weight (imageAt D J.toList)+W D.card := by
  let U:=imageAt D J.toList
  have hu:=relative_up hS
  have hc:U.card=D.card:=Finset.card_image_of_injOn (tracked_injOn hD _)
  obtain ⟨hrc,hrw⟩:=reflected_card_weight hu.1
  have hw:=lower_weight_bound (reflected_lower hu)
  change (reflected J U).card=U.card at hrc
  rw [hrc,hc] at hw
  rw [hc] at hrw
  change J.card*D.card≤weight U+W D.card
  change weight U+weight (reflected J U)=J.card*D.card at hrw
  change weight (reflected J U)≤W D.card at hw
  rw [←hrw]
  exact Nat.add_le_add_left hw _

theorem relative_complement_lower {U:Family α} {J:Finset α} (hU:UpperOn J U) :
    IsLower (J.powerset\U) := by
  intro X hX Y hYX
  obtain ⟨hxs,hx⟩:=Finset.mem_sdiff.mp hX
  have hY : Y⊆J:=hYX.trans (Finset.mem_powerset.mp hxs)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr hY,
    fun hy=>hx (hU.2 _ hy _ hYX (Finset.mem_powerset.mp hxs))⟩

theorem relative_complement_card_weight {U:Family α} {J:Finset α} (hU:support U J) :
    let B:=J.powerset\U
    B.card+U.card=2^J.card ∧ weight B+weight U=W (2^J.card) := by
  have hs:U⊆J.powerset:=fun A ha=>Finset.mem_powerset.mpr (hU A ha)
  refine ⟨by simpa only [Finset.card_powerset] using Finset.card_sdiff_add_card_eq_card hs,?_⟩
  rw [←powerset_weight_W]
  exact Finset.sum_sdiff hs

#print axioms box_budget
#print axioms shifted_budget
#print axioms reflected_weight_bound
end
end UCSizeStability.DenseFC
