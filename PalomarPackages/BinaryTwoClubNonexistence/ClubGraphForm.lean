module
public import ClubChart
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
@[expose] public section
namespace BinaryTwoClub
open Module Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

theorem club_graph_form (n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsTwoClub n U)(hc:Fintype.card K=2^n) :
    ∃ (W:Submodule (ZMod 2) (K×K)) (f:K→ₗ[ZMod 2] K),IsTwoClub n W ∧
      ∀ p:K×K,p∈W ↔ p.2=f p.1 := by
  obtain ⟨W,hW,hvert⟩ := club_vertical_free n U hu hc
  let π : W→ₗ[ZMod 2] K := (LinearMap.fst (ZMod 2) K K).comp W.subtype
  have hi : Function.Injective π := by
    intro p q he
    apply Subtype.ext
    have hz : p.val-q.val=0:=hvert (p.val-q.val) (W.sub_mem p.property q.property) (by
      change p.val.1-q.val.1=0
      exact sub_eq_zero.mpr he)
    exact sub_eq_zero.mp hz
  let _ := Fintype.ofFinite W
  have hcard : Fintype.card W=Fintype.card K := by
    rw [←Nat.card_eq_fintype_card,club_card,hW.1,hc]
  have hs : Function.Surjective π := (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq hcard)).mp hi
  let e:W≃ₗ[ZMod 2]K := LinearEquiv.ofBijective π ⟨hi,hs⟩
  let f : K→ₗ[ZMod 2] K := ((LinearMap.snd (ZMod 2) K K).comp W.subtype).comp e.symm.toLinearMap
  refine ⟨W,f,hW,?_⟩
  intro p
  constructor
  · intro hp
    have he : e ⟨p,hp⟩=p.1 := rfl
    change p.2=(e.symm p.1).val.2
    rw [←he,e.symm_apply_apply]
  · intro hp
    have he : (e.symm p.1).val.1=p.1:=e.apply_symm_apply p.1
    have h : (e.symm p.1).val=p := Prod.ext he hp.symm
    rw [←h]
    exact (e.symm p.1).property

def slope (f:K→ₗ[ZMod 2] K)(x:Kˣ) : K := f (x:K)/(x:K)

def slopeFiber (f:K→ₗ[ZMod 2] K)(a:K) := {x:Kˣ // slope f x=a}

theorem slope_eq_mul (f:K→ₗ[ZMod 2] K)(x:Kˣ)(a:K) :
    slope f x=a ↔ f (x:K)=a*(x:K) := div_eq_iff (Units.ne_zero x)

theorem slopeFiber_card (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hW:∀p:K×K,p∈W↔p.2=f p.1)(a:K) :
    Nat.card (slopeFiber f a)=2^finrank (ZMod 2) ↥(W⊓(projectiveLine (some a)).restrictScalars (ZMod 2))-1 := by
  let I:=W⊓(projectiveLine (some a)).restrictScalars (ZMod 2)
  let e : slopeFiber f a ≃ {p:I // p≠0} :=
    { toFun:=fun x => ⟨⟨((x.val:K),f (x.val:K)),⟨(hW _).mpr rfl,(mem_slope _ a).mpr ((slope_eq_mul _ _ _).mp x.property)⟩⟩,by
        intro hz
        have he:=congrArg (fun p:I=>p.val.1) hz
        exact Units.ne_zero x.val he⟩
      invFun:=fun p =>
        let hp : p.val.val.1≠0 := by
          intro hz
          apply p.property
          apply Subtype.ext
          ext
          · exact hz
          · exact ((hW _).mp p.val.property.1).trans (by rw [hz,map_zero];rfl)
        ⟨Units.mk0 _ hp,(slope_eq_mul _ _ _).mpr (((hW _).mp p.val.property.1).symm.trans ((mem_slope _ _).mp p.val.property.2))⟩
      left_inv:=by intro x; apply Subtype.ext; apply Units.ext; rfl
      right_inv:=by
        intro p; apply Subtype.ext; apply Subtype.ext
        ext
        · rfl
        · exact ((hW _).mp p.val.property.1).symm }
  rw [Nat.card_congr e]
  let _ := Fintype.ofFinite I
  let _ : DecidablePred (fun p:I=>p≠0) := Classical.decPred _
  let _ : DecidablePred (fun p:I=>p=0) := Classical.decPred _
  let _ := Fintype.ofFinite {p:I // p≠0}
  let _ := Fintype.ofFinite {p:I // p=0}
  have hh : Nat.card {p:I // p≠0}=Nat.card I-1 := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun p:I=>p=0)]
    simp
  rw [hh,club_card I]

theorem slope_fiber_spectrum (n:ℕ)(U:Submodule (ZMod 2) (K×K))
    (hu:IsTwoClub n U)(hc:Fintype.card K=2^n) :
    ∃ f:K→ₗ[ZMod 2] K,∃ w:K,Nat.card (slopeFiber f w)=3 ∧
      ∀ a:K,a≠w → Nat.card (slopeFiber f a)≤1 := by
  obtain ⟨W,f,hW,hgraph⟩ := club_graph_form n U hu hc
  obtain ⟨_,P,hP,hI,hother⟩:=hW
  obtain ⟨t,ht⟩:=projectiveLine_surj P hP
  cases t with
  | none =>
    rw [←ht] at hI
    have he : W⊓(projectiveLine (none:Option K)).restrictScalars (ZMod 2)=⊥ := by
      ext p
      constructor
      · intro hp
        have h0 := (mem_vertical p).mp hp.2
        rw [Submodule.mem_bot]
        ext
        · exact h0
        · rw [(hgraph _).mp hp.1,h0,map_zero]; rfl
      · intro hp
        rw [Submodule.mem_bot] at hp
        rw [hp]
        exact Submodule.zero_mem _
    rw [he,finrank_bot] at hI
    omega
  | some w =>
    refine ⟨f,w,?_,?_⟩
    · rw [slopeFiber_card W f hgraph,ht,hI]; decide
    · intro a ha
      have hn : projectiveLine (some a)≠P := by
        rw [←ht]
        intro h
        exact ha (Option.some.inj (projectiveLine_injective h))
      have hh := hother _ (projectiveLine_finrank (some a)) hn
      rw [slopeFiber_card W f hgraph]
      have hh' : finrank (ZMod 2) ↥(W⊓(projectiveLine (some a)).restrictScalars (ZMod 2))=0 ∨
          finrank (ZMod 2) ↥(W⊓(projectiveLine (some a)).restrictScalars (ZMod 2))=1 := by omega
      rcases hh' with h0|h1
      · simp [h0]
      · simp [h1]

end
end BinaryTwoClub
