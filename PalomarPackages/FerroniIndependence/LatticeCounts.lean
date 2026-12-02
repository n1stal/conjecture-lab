module
public import EhrhartKernel
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section

open Finset
namespace FerroniIndependence

abbrev Comp (α : Type) [Fintype α] (N : ℕ) := { f : α → ℕ // ∑ i, f i = N }
abbrev Bound (α : Type) [Fintype α] (N : ℕ) := { f : α → ℕ // ∑ i, f i ≤ N }

noncomputable instance compFintype (α : Type) [Fintype α] (N : ℕ) : Fintype (Comp α N) := by
  classical
  exact Fintype.ofEquiv _ (Sym.equivNatSumOfFintype α N)

theorem comp_card (α : Type) [Fintype α] (N : ℕ) :
    Nat.card (Comp α N) = (Fintype.card α + N - 1).choose N := by
  classical
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype α N),Sym.natCard_sym_eq_choose,Nat.card_eq_fintype_card]

noncomputable def boundCompEquiv (α : Type) [Fintype α] (N : ℕ) : Bound α N ≃ Comp (Option α) N where
  toFun f := ⟨fun o => o.elim (N-∑ i, f.val i) f.val, by
    rw [Fintype.sum_option]
    change N-(∑ i, f.val i)+(∑ i, f.val i)=N
    exact Nat.sub_add_cancel f.prop⟩
  invFun f := ⟨fun i => f.val (some i), by
    have h := f.prop
    rw [Fintype.sum_option] at h
    change (∑ i, f.val (some i))≤N
    omega⟩
  left_inv f := by ext i; rfl
  right_inv f := by
    apply Subtype.ext
    funext o
    cases o with
    | none =>
      have h := f.prop
      rw [Fintype.sum_option] at h
      change N-(∑ i, f.val (some i))=f.val none
      omega
    | some i => rfl

noncomputable instance boundFintype (α : Type) [Fintype α] (N : ℕ) : Fintype (Bound α N) :=
  Fintype.ofEquiv _ (boundCompEquiv α N).symm

theorem bound_card (α : Type) [Fintype α] (N : ℕ) :
    Nat.card (Bound α N) = (N+Fintype.card α).choose (Fintype.card α) := by
  rw [Nat.card_congr (boundCompEquiv α N),comp_card,Fintype.card_option,
    show Fintype.card α+1+N-1=N+Fintype.card α by omega,
    ← Nat.choose_symm (by omega : N≤N+Fintype.card α)]
  congr 2
  omega

noncomputable def compReindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (N : ℕ) :
    Comp α N ≃ Comp β N where
  toFun f := ⟨fun b => f.val (e.symm b), by simpa only [Equiv.sum_comp] using f.prop⟩
  invFun f := ⟨fun a => f.val (e a), by simpa only [Equiv.sum_comp] using f.prop⟩
  left_inv f := by ext a; simp
  right_inv f := by ext b; simp

noncomputable def compSum (α β : Type) [Fintype α] [Fintype β] (N : ℕ) :
    Comp (α ⊕ β) N ≃
      { f : (α→ℕ) × (β→ℕ) // (∑ i, f.1 i)+(∑ i,f.2 i)=N } where
  toFun f := ⟨(fun a => f.val (Sum.inl a),fun b => f.val (Sum.inr b)),by simpa only [Fintype.sum_sum_type] using f.prop⟩
  invFun f := ⟨Sum.elim f.val.1 f.val.2,by simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using f.prop⟩
  left_inv f := by
    apply Subtype.ext; funext i; cases i <;> rfl
  right_inv f := by apply Subtype.ext; rfl

noncomputable def splitSub {α : Type} (p r : α→Prop) (hr : ∀ x,r x→p x) :
    {x // p x} ≃ ({x // r x} ⊕ {x // p x ∧ ¬r x}) := by
  classical
  exact {
    toFun := fun x => if h : r x.val then Sum.inl ⟨x.val,h⟩ else Sum.inr ⟨x.val,x.prop,h⟩
    invFun := fun z => z.elim (fun x => ⟨x.val,hr x.val x.prop⟩) (fun x => ⟨x.val,x.prop.1⟩)
    left_inv := by intro x; dsimp; split_ifs <;> rfl
    right_inv := by intro z; cases z with
      | inl x => simp [x.prop]
      | inr x => simp [x.prop.2]
  }

noncomputable def badCount (α β : Type) [Fintype α] [Fintype β] (q : ℕ) : ℕ :=
  Nat.card { f : Comp (α ⊕ β) (2*q) // q < ∑ i : α, f.val (Sum.inl i) }

noncomputable def optionSwap (α β : Type) : Option α ⊕ β ≃ α ⊕ Option β where
  toFun x := match x with
    | .inl none => .inr none
    | .inl (some a) => .inl a
    | .inr b => .inr (some b)
  invFun x := match x with
    | .inl a => .inl (some a)
    | .inr none => .inl none
    | .inr (some b) => .inr b
  left_inv x := by rcases x with o|b; cases o <;> rfl; rfl
  right_inv x := by rcases x with a|o; rfl; cases o <;> rfl

theorem badCount_qzero (α β : Type) [Fintype α] [Fintype β] : badCount α β 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  intro x
  have h := x.val.prop
  rw [Fintype.sum_sum_type] at h
  have := x.prop
  omega

theorem badCount_step (α β : Type) [Fintype α] [Fintype β] (q : ℕ) (hq:0<q) :
    badCount (Option α) β q = badCount α (Option β) q + Nat.card (Bound α q)*Nat.card (Bound β (q-1)) := by
  let ι := Comp (Option α ⊕ β) (2*q)
  let p : ι→Prop := fun f => q<∑ i : Option α, f.val (Sum.inl i)
  let r : ι→Prop := fun f => q<∑ i : α, f.val (Sum.inl (some i))
  have hr : ∀ f,r f→p f := by intro f h; dsimp [p,r] at *; rw [Fintype.sum_option]; omega
  have e := splitSub p r hr
  have old : Nat.card {f // r f} = badCount α (Option β) q := by
    apply Nat.card_congr
    apply (compReindex (optionSwap α β) (2*q)).subtypeEquiv
    intro f
    rfl
  have hnew : Nat.card {f // p f ∧ ¬r f} = Nat.card (Bound α q)*Nat.card (Bound β (q-1)) := by
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact {
      toFun := fun f => (⟨fun i => f.val.val (Sum.inl (some i)),by
        have hf := f.prop.2
        change ¬ q<∑ i : α, f.val.val (Sum.inl (some i)) at hf
        change (∑ i : α, f.val.val (Sum.inl (some i)))≤q
        omega⟩,
        ⟨fun i => f.val.val (Sum.inr i),by
          have h := f.val.prop
          rw [Fintype.sum_sum_type,Fintype.sum_option] at h
          have hp := f.prop.1
          dsimp [p] at hp
          rw [Fintype.sum_option] at hp
          change (∑ i:β, f.val.val (Sum.inr i))≤q-1
          omega⟩)
      invFun := fun x =>
        let v := fun (i : Option α ⊕ β) => match i with
          | .inl none => 2*q-(∑ a,x.1.val a)-(∑ b,x.2.val b)
          | .inl (some a) => x.1.val a
          | .inr b => x.2.val b
        ⟨⟨v,by
          rw [Fintype.sum_sum_type,Fintype.sum_option]
          change 2*q-(∑ a,x.1.val a)-(∑ b,x.2.val b)+(∑ a,x.1.val a)+(∑ b,x.2.val b)=2*q
          have h1 := x.1.prop; have h2 := x.2.prop; omega⟩,
        by
          constructor
          · dsimp [p]; rw [Fintype.sum_option]
            change q<2*q-(∑ a,x.1.val a)-(∑ b,x.2.val b)+(∑ a,x.1.val a)
            have h1 := x.1.prop; have h2 := x.2.prop; omega
          · change ¬ q<(∑ i:α, x.1.val i); have h := x.1.prop; omega⟩
      left_inv := by
        intro f
        apply Subtype.ext
        apply Subtype.ext
        funext i
        rcases i with o|b
        · cases o with
          | some a => rfl
          | none =>
            have h := f.val.prop
            rw [Fintype.sum_sum_type,Fintype.sum_option] at h
            change 2*q-(∑ a,f.val.val (Sum.inl (some a)))-(∑ b,f.val.val (Sum.inr b))=f.val.val (Sum.inl none)
            omega
        · rfl
      right_inv := by intro x; apply Prod.ext <;> apply Subtype.ext <;> rfl
    }
  change Nat.card {f//p f}=_
  rw [Nat.card_congr e,Nat.card_sum,old,hnew]

end FerroniIndependence

namespace FerroniIndependence

theorem badCount_congr {α α' β β' : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    (e : α ≃ α') (f : β ≃ β') (q : ℕ) :
    badCount α β q = badCount α' β' q := by
  unfold badCount
  apply Nat.card_congr
  apply (compReindex (Equiv.sumCongr e f) (2*q)).subtypeEquiv
  intro z
  change (q<∑ i:α, z.val (Sum.inl i)) ↔ q<∑ i:α', z.val (Sum.inl (e.symm i))
  rw [show (∑ i:α', z.val (Sum.inl (e.symm i))) = ∑ i:α, z.val (Sum.inl i) from Equiv.sum_comp e.symm (fun i => z.val (Sum.inl i))]

theorem badCount_fin (a b q : ℕ) (hb : 0<b) :
    badCount (Fin a) (Fin b) q =
      ∑ k ∈ range a, (q+k).choose k * (q+(a+b-k-1)-1).choose (a+b-k-1) := by
  by_cases hq : q=0
  · subst q
    rw [badCount_qzero]
    symm
    apply sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    rw [Nat.choose_eq_zero_of_lt (by omega : 0+(a+b-k-1)-1 < a+b-k-1)]
    simp
  have hq' : 0<q := by omega
  induction a generalizing b with
  | zero =>
    simp only [sum_range_zero]
    unfold badCount
    apply Nat.card_eq_zero.mpr
    left
    constructor
    intro x
    have h := x.prop
    simp at h
  | succ a ih =>
    rw [badCount_congr (finSuccEquiv a) (Equiv.refl (Fin b)),
      badCount_step (Fin a) (Fin b) q hq',
      badCount_congr (Equiv.refl (Fin a)) (finSuccEquiv b).symm,
      ih (b+1) (by omega),bound_card,bound_card,Fintype.card_fin,Fintype.card_fin,sum_range_succ]
    rw [show a+1+b=a+(b+1) by omega, show a+(b+1)-a-1=b by omega]
    rw [show q-1+b=q+b-1 by omega]

theorem badCount_formula (α β : Type) [Fintype α] [Fintype β] (q : ℕ)
    (hb : 0<Fintype.card β) :
    badCount α β q =
      ∑ k ∈ range (Fintype.card α), (q+k).choose k *
        (q+(Fintype.card α+Fintype.card β-k-1)-1).choose (Fintype.card α+Fintype.card β-k-1) := by
  rw [badCount_congr (Fintype.equivFin α) (Fintype.equivFin β)]
  exact badCount_fin _ _ _ hb

end FerroniIndependence
