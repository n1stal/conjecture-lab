module
public import VectorRank
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace BinaryMW
open Finset Classical
noncomputable section
variable {E:Type*} [hE:Fintype E] [hD:DecidableEq E]
abbrev NonemptyBool := {s:Finset Bool // s.Nonempty}

def coordSet (S:Finset (E×Bool)) (e:E) : Finset Bool := Finset.univ.filter (fun b=>(e,b)∈S)

omit hE in
theorem mem_coordSet (S:Finset (E×Bool)) (e:E) (b:Bool) : b∈coordSet S e ↔ (e,b)∈S:=by simp [coordSet]

omit hE in
theorem coordSet_nonempty (S:Finset (E×Bool)) (e:E) :
    (coordSet S e).Nonempty ↔ e∈support S := by
  constructor
  · rintro ⟨b,hb⟩
    exact Finset.mem_image.mpr ⟨(e,b),(mem_coordSet S e b).mp hb,rfl⟩
  · intro h
    obtain ⟨p,hp,hpe⟩:=Finset.mem_image.mp h
    exact ⟨p.2,(mem_coordSet S e p.2).mpr (by simpa [←hpe] using hp)⟩

def fromCoords (U:Finset E) (f:↥U→NonemptyBool) : Finset (E×Bool) :=
  Finset.univ.filter fun p=>∃ h:p.1∈U,p.2∈(f ⟨p.1,h⟩).val

theorem mem_fromCoords (U:Finset E) (f:↥U→NonemptyBool) (p:E×Bool) :
    p∈fromCoords U f ↔ ∃ h:p.1∈U,p.2∈(f ⟨p.1,h⟩).val := by simp [fromCoords]

theorem support_fromCoords (U:Finset E) (f:↥U→NonemptyBool) :
    support (fromCoords U f)=U := by
  ext e
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact ((mem_fromCoords U f p).mp hp).choose
  · intro h
    obtain ⟨b,hb⟩:=(f ⟨e,h⟩).property
    exact Finset.mem_image.mpr ⟨(e,b),(mem_fromCoords U f _).mpr ⟨h,hb⟩,rfl⟩

def supportFiberEquiv (U:Finset E) : {S:Finset (E×Bool)//support S=U} ≃ (↥U→NonemptyBool) where
  toFun S e := ⟨coordSet S.val e.val,(coordSet_nonempty S.val e.val).mpr (by rw [S.property];exact e.property)⟩
  invFun f := ⟨fromCoords U f,support_fromCoords U f⟩
  left_inv S := by
    apply Subtype.ext
    ext p
    rw [mem_fromCoords]
    constructor
    · rintro ⟨_,hp⟩
      exact (mem_coordSet S.val p.1 p.2).mp hp
    · intro hp
      refine ⟨?_,(mem_coordSet S.val p.1 p.2).mpr hp⟩
      rw [←S.property]
      exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
  right_inv f := by
    funext e
    apply Subtype.ext
    ext b
    rw [mem_coordSet,mem_fromCoords]
    exact ⟨fun h=>h.choose_spec,fun h=>⟨e.property,h⟩⟩

def coordsPairEquiv (U:Finset E) (f:↥U→NonemptyBool) :
    ↥(fromCoords U f) ≃ (Σ e:↥U,↥(f e).val) where
  toFun p := by
    let h:∃ h:p.val.1∈U,p.val.2∈(f ⟨p.val.1,h⟩).val:=(mem_fromCoords U f p.val).mp p.property
    exact ⟨⟨p.val.1,h.choose⟩,⟨p.val.2,h.choose_spec⟩⟩
  invFun q := ⟨(q.1.val,q.2.val),(mem_fromCoords U f _).mpr ⟨q.1.property,q.2.property⟩⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv q := by cases q; rfl

theorem fromCoords_card (U:Finset E) (f:↥U→NonemptyBool) :
    (fromCoords U f).card=∑e:↥U,(f e).val.card:=by
  have h:=Fintype.card_congr (coordsPairEquiv U f)
  rw [Fintype.card_coe,Fintype.card_sigma] at h
  simpa only [Fintype.card_coe] using h

theorem nonemptyBool_cases : ∀ s:NonemptyBool,s.val={false}∨s.val={true}∨s.val={false,true} := by decide

theorem bool_weight_sum (z:ℝ) : (∑s:NonemptyBool,z^s.val.card)=2*z+z^2 := by
  let A:NonemptyBool:=⟨{false},by decide⟩
  let B:NonemptyBool:=⟨{true},by decide⟩
  let C:NonemptyBool:=⟨{false,true},by decide⟩
  have he:(Finset.univ:Finset NonemptyBool)={A,B,C}:=by decide
  rw [he,Finset.sum_insert (by decide : A∉({B,C}:Finset NonemptyBool)),Finset.sum_insert (by decide : B∉({C}:Finset NonemptyBool)),Finset.sum_singleton]
  change z^1+ (z^1+z^2)=2*z+z^2
  ring

theorem support_weight_sum (U:Finset E) (z:ℝ) :
    (∑S:{S:Finset (E×Bool)//support S=U},z^S.val.card)=(2*z+z^2)^U.card := by
  calc
    _ = ∑f:↥U→NonemptyBool,z^(fromCoords U f).card:=by
      apply Fintype.sum_equiv (supportFiberEquiv U)
      intro S
      congr 1
      exact congrArg (fun T:{S:Finset (E×Bool)//support S=U}=>T.val.card) ((supportFiberEquiv U).left_inv S).symm
    _ = ∑f:↥U→NonemptyBool,∏e:↥U,z^(f e).val.card:=by
      apply Finset.sum_congr rfl
      intro f _
      rw [fromCoords_card,Finset.prod_pow_eq_pow_sum]
    _ = _:=by rw [←Fintype.prod_sum (fun (_:↥U) (s:NonemptyBool)=>z^s.val.card)];simp [bool_weight_sum]
#print axioms support_weight_sum
end
end BinaryMW
