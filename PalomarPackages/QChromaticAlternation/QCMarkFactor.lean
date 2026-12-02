module
public import QCStableIE
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
open Finset Function
namespace QC
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]

instance (W:Finset V) (f:V→V) : Decidable (MarkCover W f) :=
  inferInstanceAs (Decidable (∀v,HasMark W f v))

abbrev MarkChoice (f:V→V) (a:PartType f) :=
  {B:Finset V // B⊆fiber f a.val ∧ B.Nonempty}

def coverChoice (f:V→V) : {W:Finset V // MarkCover W f} ≃ (∀a:PartType f,MarkChoice f a) := by
  classical
  refine
    { toFun := fun W a => ⟨W.val∩fiber f a.val, inter_subset_right, ?_⟩
      invFun := fun C => ⟨(univ:Finset (PartType f)).biUnion fun a=>(C a).val,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h:=W.property (partRep f a)
    obtain ⟨w,hw,he⟩:=h
    rw [partRep_val f a] at he
    exact ⟨w,mem_inter.mpr ⟨hw,(mem_fiber f _ _).mpr he⟩⟩
  · intro v
    obtain ⟨w,hw⟩:=(C (partOf f v)).property.2
    exact ⟨w,mem_biUnion.mpr ⟨partOf f v,mem_univ _,hw⟩,
      (mem_fiber f _ _).mp ((C _).property.1 hw)⟩
  · intro W
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      obtain ⟨a,_,ha⟩:=mem_biUnion.mp hv
      exact (mem_inter.mp ha).1
    · intro hv
      exact mem_biUnion.mpr ⟨partOf f v,mem_univ _,mem_inter.mpr ⟨hv,
        (mem_fiber f _ _).mpr rfl⟩⟩
  · intro C
    funext a
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      obtain ⟨ha,hf⟩:=mem_inter.mp hv
      obtain ⟨b,_,hb⟩:=mem_biUnion.mp ha
      have he:a=b:=Subtype.ext ((mem_fiber f _ _).mp hf |>.symm.trans
        ((mem_fiber f _ _).mp ((C b).property.1 hb)))
      rwa [he]
    · intro hv
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,mem_univ _,hv⟩,(C a).property.1 hv⟩

lemma coverChoice_card (f:V→V) (W:{W:Finset V // MarkCover W f}) :
    ∑ a:PartType f, ((coverChoice f W a).val).card=W.val.card := by
  classical
  have h : ((univ:Finset (PartType f)).biUnion fun a=>(coverChoice f W a).val)=W.val :=
    congrArg Subtype.val ((coverChoice f).left_inv W)
  rw [←h,Finset.card_biUnion]
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro v h1 h2
  exact hab (Subtype.ext (((mem_fiber f _ _).mp ((coverChoice f W a).property.1 h1)).symm.trans
      ((mem_fiber f _ _).mp ((coverChoice f W b).property.1 h2))))

lemma coverChoice_excess (f:V→V) (W:{W:Finset V // MarkCover W f}) :
    ∑ a:PartType f, (((coverChoice f W a).val).card-1)=W.val.card-(parts f).card := by
  classical
  have hc (a:PartType f):0<((coverChoice f W a).val).card :=
    Finset.card_pos.mpr (coverChoice f W a).property.2
  have h0 : (∑ a:PartType f,(((coverChoice f W a).val).card-1)) + (parts f).card =
      ∑ a:PartType f, ((coverChoice f W a).val).card := by
    have he:Fintype.card (PartType f)=(parts f).card:=by simp [PartType]
    rw [←he,←Finset.card_univ,card_eq_sum_ones,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro a _
    have :=hc a; omega
  rw [coverChoice_card] at h0
  omega

/-- Generic partitioned marking enumeration, including weights for every nonempty
chosen subset of each part. -/
theorem coverChoice_sum_product {R:Type*} [CommSemiring R] (f:V→V)
    (w:∀ a:PartType f,MarkChoice f a→R) :
    ∑ W:{W:Finset V // MarkCover W f},∏ a:PartType f,w a (coverChoice f W a)
      =∏ a:PartType f,∑ B:MarkChoice f a,w a B := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (coverChoice f) _ _ (fun _=>rfl)

#print axioms coverChoice_excess
#print axioms coverChoice_sum_product
end
end QC
