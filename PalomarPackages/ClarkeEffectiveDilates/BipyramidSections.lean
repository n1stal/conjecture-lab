module
public import BipyramidShift
public import VeroneseFinite
public import Mathlib.Data.Fintype.Card
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open Finset
noncomputable section

def band (k:ℕ):Type := {w:ℤ // w.natAbs≤k}

def bandParam (k:ℕ):Unit⊕(Fin k × Bool)→band k
  | Sum.inl _ => ⟨0,by simp⟩
  | Sum.inr (i,b) => ⟨if b then ((k-i.val:ℕ):ℤ) else -((k-i.val:ℕ):ℤ),by
      cases b <;> simp <;> omega⟩

theorem bandParam_bij (k:ℕ):Function.Bijective (bandParam k):=by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => cases x;cases y;rfl
      | inr y =>
        rcases y with ⟨i,b⟩
        have hh:=congrArg Subtype.val h
        cases b <;> simp [bandParam] at hh <;> omega
    | inr x =>
      rcases x with ⟨i,b⟩
      cases y with
      | inl y =>
        have hh:=congrArg Subtype.val h
        cases b <;> simp [bandParam] at hh <;> omega
      | inr y =>
        rcases y with ⟨j,c⟩
        have hh:=congrArg Subtype.val h
        cases b <;> cases c <;> simp [bandParam] at hh
        · have hij:i=j:=Fin.ext (by omega);subst j;rfl
        · omega
        · omega
        · have hij:i=j:=Fin.ext (by omega);subst j;rfl
  · intro w
    by_cases h:w.val=0
    · refine ⟨Sum.inl (),Subtype.ext ?_⟩
      simpa [bandParam] using h.symm
    · let i:Fin k:=⟨k-w.val.natAbs,by have:=w.property;omega⟩
      by_cases hp:0<w.val
      · refine ⟨Sum.inr (i,true),Subtype.ext ?_⟩
        change ((k-i.val:ℕ):ℤ)=w.val
        have hw:=w.property
        dsimp [i]
        have H: k-(k-w.val.natAbs)=w.val.natAbs:=by omega
        rw [H,Int.natCast_natAbs,abs_of_pos hp]
      · refine ⟨Sum.inr (i,false),Subtype.ext ?_⟩
        change -((k-i.val:ℕ):ℤ)=w.val
        have hw:=w.property
        dsimp [i]
        have H:k-(k-w.val.natAbs)=w.val.natAbs:=by omega
        rw [H,Int.natCast_natAbs,abs_of_neg (by omega : w.val<0),neg_neg]

def bandEquiv (k:ℕ):Unit⊕(Fin k × Bool)≃band k:=Equiv.ofBijective (bandParam k) (bandParam_bij k)

theorem bandParam_height (k:ℕ) (i:Fin k) (b:Bool):
    k-(bandParam k (Sum.inr (i,b))).val.natAbs=i.val:=by
  cases b <;> simp [bandParam] <;> omega

theorem point_remainder {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (height:Fin d)
    (hv:v∈V) (hu:u∈V) (hV:∀x∈V,x height=1) (k:ℕ)
    (x:pointsAt (bipyramidVertices V v u) height.castSucc k):
    let w:=x.val (Fin.last d)
    let z:=fun j:Fin d=>Fin.init x.val j-bipyramidShift v u w j
    actualCone V z ∧ w.natAbs≤k ∧ z height=((k-w.natAbs:ℕ):ℤ):=by
  dsimp only
  have hc:actualCone V (fun j:Fin d=>Fin.init x.val j-bipyramidShift v u (x.val (Fin.last d)) j) :=
    (shift_cast V v u hv hu (Fin.init x.val) _).mp (by rw [Fin.snoc_init_self];exact x.property.1)
  have hh:=actualCone_nonneg_height V height hV _ hc
  have H:=shift_height v u height (hV _ hv) (hV _ hu) (x.val (Fin.last d))
  rw [H] at hh
  change 0≤x.val height.castSucc-((x.val (Fin.last d)).natAbs:ℤ) at hh
  rw [x.property.2] at hh
  refine ⟨hc,by omega,?_⟩
  rw [H]
  change x.val height.castSucc-((x.val (Fin.last d)).natAbs:ℤ)=_
  rw [x.property.2]
  omega

def sectionLift {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (height:Fin d)
    (hv:v∈V) (hu:u∈V) (hV:∀x∈V,x height=1) (k:ℕ)
    (w:band k) (z:pointsAt V height (k-w.val.natAbs)):
    pointsAt (bipyramidVertices V v u) height.castSucc k :=
  ⟨Fin.snoc (fun j=>z.val j+bipyramidShift v u w.val j) w.val,by
    constructor
    · apply (shift_cast V v u hv hu _ _).mpr
      simpa using z.property.1
    · rw [Fin.snoc_castSucc,shift_height v u height (hV _ hv) (hV _ hu),z.property.2]
      have:=w.property
      omega⟩

theorem sections_bijective {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (height:Fin d)
    (hv:v∈V) (hu:u∈V) (hV:∀x∈V,x height=1) (k:ℕ):
    Function.Bijective (fun y:(w:band k)×pointsAt V height (k-w.val.natAbs)=>
      sectionLift V v u height hv hu hV k y.1 y.2):=by
  constructor
  · rintro ⟨w,z⟩ ⟨w',z'⟩ h
    have hw: w=w':=Subtype.ext (by
      have H:=congrArg (fun x=>x.val (Fin.last d)) h
      simpa [sectionLift] using H)
    subst w'
    have hz:z=z':=Subtype.ext (by
      funext j
      have H:=congrArg (fun x=>x.val j.castSucc) h
      simp only [sectionLift,Fin.snoc_castSucc] at H
      exact add_right_cancel H)
    subst z'
    rfl
  · intro x
    have H:=point_remainder V v u height hv hu hV k x
    dsimp only at H
    let w:band k:=⟨x.val (Fin.last d),H.2.1⟩
    let z:pointsAt V height (k-w.val.natAbs):=
      ⟨fun j=>Fin.init x.val j-bipyramidShift v u w.val j,H.1,H.2.2⟩
    refine ⟨⟨w,z⟩,Subtype.ext ?_⟩
    change Fin.snoc (fun j=>Fin.init x.val j-bipyramidShift v u w.val j+
      bipyramidShift v u w.val j) w.val=x.val
    simp [w,Fin.snoc_init_self]

def sectionEquiv {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (height:Fin d)
    (hv:v∈V) (hu:u∈V) (hV:∀x∈V,x height=1) (k:ℕ):
    ((w:band k)×pointsAt V height (k-w.val.natAbs))≃
      pointsAt (bipyramidVertices V v u) height.castSucc k :=
  Equiv.ofBijective _ (sections_bijective V v u height hv hu hV k)

end
end ClarkeDilates
