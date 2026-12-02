module
public import Model
public import Difference
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Rev
@[expose] public section
open Polynomial Finset
namespace FMPOrderRoots

def starRel {d:ℕ} (x y : Option (Fin d)) : Prop := x=none ∨ x=y

theorem starAxioms (d:ℕ) : PosetAxioms (@starRel d) := by
  refine ⟨fun x=>Or.inr rfl,?_,?_⟩
  · intro x y hxy hyx
    rcases hxy with h|h
    · subst x
      rcases hyx with h|h <;> simp [h]
    · exact h
  · intro x y z hxy hyz
    rcases hxy with h|h
    · exact Or.inl h
    · subst y
      exact hyz

/-- For each root value r, the permitted leaf values form a chain of q-r elements. -/
def aboveEquiv {q:ℕ} (r:Fin q) : {y:Fin q // r≤y} ≃ Fin (q-r.val) where
  toFun y := ⟨y.val.val-r.val,by have h:=y.val.isLt; have he:=y.property; change r.val≤y.val.val at he; omega⟩
  invFun y := ⟨⟨r.val+y.val,by have h:=y.isLt; omega⟩,by change r.val≤r.val+y.val; omega⟩
  left_inv y := by
    apply Subtype.ext; apply Fin.ext
    have h:=y.property; change r.val≤y.val.val at h
    simp; omega
  right_inv y := by apply Fin.ext; simp

noncomputable def starMapsEquiv (d q:ℕ) :
    OrderMaps (@starRel d) q ≃ Σ r:Fin q, Fin d → {y:Fin q // r≤y} where
  toFun f := ⟨f.val none,fun i=>⟨f.val (some i),f.property none (some i) (Or.inl rfl)⟩⟩
  invFun g := ⟨fun x=>match x with | none=>g.1 | some i=>(g.2 i).val,by
    intro x y h
    rcases h with h|h
    · subst x
      cases y with
      | none=>exact le_rfl
      | some i=>exact (g.2 i).property
    · subst y; exact le_rfl⟩
  left_inv f := by
    apply Subtype.ext; funext x; cases x <;> rfl
  right_inv g := by
    cases g; rfl

theorem starMapCount (d q:ℕ) :
    Nat.card (OrderMaps (@starRel d) q)=∑ j∈range q, (j+1)^d := by
  classical
  calc
    _ = Nat.card (Σ r:Fin q, Fin d → {y:Fin q // r≤y}) :=
      Nat.card_congr (starMapsEquiv d q)
    _ = ∑ r:Fin q, (q-r.val)^d := by
      rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
      apply sum_congr rfl
      intro r _
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_congr (aboveEquiv r),Fintype.card_fin]
    _ = ∑ r:Fin q,(r.val+1)^d := by
      let e : Fin q ≃ Fin q := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
      apply Fintype.sum_equiv e
      intro r
      have h' : q-r.val=r.rev.val+1 := by simp [Fin.val_rev]; omega
      change (q-r.val)^d=(r.rev.val+1)^d
      rw [h']
    _ = _ := by simpa only using Fin.sum_univ_eq_sum_range (fun j:ℕ=>(j+1)^d) q

theorem star_actual_order (n:ℕ) (hn:0<n) (he:Even n) :
    IsOrderPolynomial (@starRel (2*n)) (starPoly n) := by
  intro q
  rw [starMapCount,star_eval n hn he]
  norm_cast

def sumRel {α β:Type} (r:α→α→Prop) (s:β→β→Prop) : Sum α β→Sum α β→Prop
  | .inl x,.inl y => r x y
  | .inr x,.inr y => s x y
  | _,_=>False

theorem sumAxioms {α β:Type} {r:α→α→Prop} {s:β→β→Prop}
    (hr:PosetAxioms r) (hs:PosetAxioms s) : PosetAxioms (sumRel r s) := by
  refine ⟨?_,?_,?_⟩
  · rintro (x|x)
    · exact hr.1 _
    · exact hs.1 _
  · intro x y hxy hyx
    cases x <;> cases y
    · exact congrArg Sum.inl (hr.2.1 _ _ hxy hyx)
    · exact False.elim hxy
    · exact False.elim hxy
    · exact congrArg Sum.inr (hs.2.1 _ _ hxy hyx)
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z
    all_goals simp_all only [sumRel]
    · exact hr.2.2 _ _ _ hxy hyz
    · exact hs.2.2 _ _ _ hxy hyz

def sumMapsEquiv {α β:Type} (r:α→α→Prop) (s:β→β→Prop) (q:ℕ) :
    OrderMaps (sumRel r s) q ≃ OrderMaps r q × OrderMaps s q where
  toFun f:=⟨⟨fun x=>f.val (.inl x),fun x y h=>f.property (.inl x) (.inl y) h⟩,
    ⟨fun x=>f.val (.inr x),fun x y h=>f.property (.inr x) (.inr y) h⟩⟩
  invFun p:=⟨Sum.elim p.1.val p.2.val,by
    intro x y h; cases x <;> cases y
    · exact p.1.property _ _ h
    · exact False.elim h
    · exact False.elim h
    · exact p.2.property _ _ h⟩
  left_inv f:=by apply Subtype.ext; funext x; cases x <;> rfl
  right_inv p:=by cases p; rfl

theorem sum_actual_order {α β:Type} {r:α→α→Prop} {s:β→β→Prop}
    {p q:ℝ[X]} (hp:IsOrderPolynomial r p) (hq:IsOrderPolynomial s q) :
    IsOrderPolynomial (sumRel r s) (p*q) := by
  intro k
  rw [eval_mul,hp k,hq k,Nat.card_congr (sumMapsEquiv r s k),Nat.card_prod,Nat.cast_mul]

end FMPOrderRoots
