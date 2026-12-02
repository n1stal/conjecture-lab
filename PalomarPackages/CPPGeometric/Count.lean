module
public import Model
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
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
namespace CPPGeometric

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


abbrev Cube (d m:ℕ) := Fin d → Fin (m+1)
abbrev Good (d m:ℕ) := {f:Cube d m // (∑ i : Fin d,(f i).val)≤m*(d-1)}
abbrev Bad (d m:ℕ) := {f:Cube d m // m*(d-1)<∑ i : Fin d,(f i).val}

theorem lattice_criterion {d m:ℕ} (hd:0<d) (hm:0<m) (z:Fin d→ℤ) :
    (∃ x∈Q d, ∀ i,(z i:ℝ)=(m:ℝ)*x i) ↔
    (∀ i,0≤z i ∧ z i≤(m:ℤ)) ∧ (∑ i,z i)≤(m*(d-1):ℕ) := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hd' : (1:ℝ)≤d:=by exact_mod_cast hd
  have hcast : ((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega)]; norm_num
  constructor
  · rintro ⟨x,hx,hxz⟩
    refine ⟨fun i=>?_,?_⟩
    · constructor
      · exact_mod_cast (show (0:ℝ)≤z i by rw [hxz]; exact mul_nonneg hm'.le (hx.1 i).1)
      · exact_mod_cast (show (z i:ℝ)≤m by rw [hxz]; nlinarith [(hx.1 i).2])
    · have hs : ∑ i,(z i:ℝ)=(m:ℝ)*∑ i,x i := by rw [mul_sum]; exact sum_congr rfl fun i _=>hxz i
      have h := mul_le_mul_of_nonneg_left hx.2 hm'.le
      have h' : ∑ i,(z i:ℝ)≤((m*(d-1):ℕ):ℝ) := by rw [hs,Nat.cast_mul,hcast]; exact h
      exact_mod_cast h'
  · rintro ⟨hz,hs⟩
    let x : Fin d→ℝ := fun i=>(z i:ℝ)/(m:ℝ)
    have hsum : (∑ i,(z i:ℝ))≤(m:ℝ)*((d:ℝ)-1) := by
      rw [←hcast,←Nat.cast_mul]
      exact_mod_cast hs
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · intro i
      change 0≤(z i:ℝ)/(m:ℝ) ∧ (z i:ℝ)/(m:ℝ)≤1
      exact ⟨div_nonneg (by exact_mod_cast (hz i).1) hm'.le,(div_le_iff₀ hm').2 (by simpa using (show (z i:ℝ)≤m by exact_mod_cast (hz i).2))⟩
    · change (∑ i,(z i:ℝ)/(m:ℝ))≤(d:ℝ)-1
      simp only [div_eq_mul_inv,←Finset.sum_mul]
      rw [←div_eq_mul_inv]
      exact (div_le_iff₀ hm').2 (by simpa [mul_comm] using hsum)
    · intro i
      dsimp [x]
      field_simp

noncomputable def latticeGood (d m:ℕ) (hd:0<d) (hm:0<m) :
    Lattice d m ≃ Good d m where
  toFun z := by
    have h:=(lattice_criterion hd hm z.val).mp z.prop
    let f : Cube d m := fun i=>⟨(z.val i).toNat,by
      have hz:= (h.1 i).2
      have hnon:= (h.1 i).1
      omega⟩
    refine ⟨f,?_⟩
    have heq : ((∑ i : Fin d,(f i).val):ℤ) = ∑ i,z.val i := by
      apply sum_congr rfl
      intro i _
      exact Int.toNat_of_nonneg (h.1 i).1
    have hs : ((∑ i : Fin d,(f i).val):ℤ)≤(m*(d-1):ℕ) := by rw [heq]; exact h.2
    exact_mod_cast hs
  invFun f := ⟨fun i=>(f.val i).val, (lattice_criterion hd hm _).mpr
    ⟨fun i=>⟨by positivity,by exact_mod_cast (Nat.le_of_lt_succ (f.val i).isLt)⟩,
      by exact_mod_cast f.prop⟩⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    exact Int.toNat_of_nonneg ((lattice_criterion hd hm z.val).mp z.prop|>.1 i|>.1)
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp

theorem deficit_sum (d m:ℕ) (f:Cube d m) :
    (∑ i : Fin d, (m-(f i).val))+(∑ i : Fin d,(f i).val)=m*d := by
  rw [←sum_add_distrib]
  have h : (∑ i,(m-(f i).val+(f i).val))=∑ _i:Fin d,m:=by
    apply sum_congr rfl
    intro i _
    apply Nat.sub_add_cancel
    exact Nat.le_of_lt_succ (f i).isLt
  rw [h]
  simp [mul_comm]

theorem bad_iff_deficit (d m:ℕ) (hd:0<d) (hm:0<m) (f:Cube d m) :
    m*(d-1)<∑ i : Fin d,(f i).val ↔ (∑ i : Fin d, (m-(f i).val))≤m-1 := by
  have h:=deficit_sum d m f
  have hmd : m*(d-1)+m=m*d := by rw [←Nat.mul_succ]; congr; omega
  omega

noncomputable def badBound (d m:ℕ) (hd:0<d) (hm:0<m) :
    Bad d m ≃ Bound (Fin d) (m-1) where
  toFun f := ⟨fun i=>m-(f.val i).val,(bad_iff_deficit d m hd hm f.val).mp f.prop⟩
  invFun y := by
    have hy (i:Fin d) : y.val i≤m := (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)).trans (y.prop.trans (Nat.sub_le _ _))
    let f : Cube d m:=fun i=>⟨m-y.val i,by omega⟩
    refine ⟨f,(bad_iff_deficit d m hd hm f).mpr ?_⟩
    have he : (∑ i : Fin d, (m-(f i).val)) = ∑ i,y.val i := by
      apply sum_congr rfl
      intro i _
      dsimp [f]
      have := hy i
      omega
    rw [he]
    exact y.prop
  left_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change m-(m-(f.val i).val)=(f.val i).val
    have := (f.val i).isLt
    omega
  right_inv y := by
    apply Subtype.ext
    funext i
    change m-(m-y.val i)=y.val i
    have hy:(y.val i)≤∑ j,y.val j := single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
    have := y.prop
    omega

noncomputable def cubeSplit (d m:ℕ) : Cube d m ≃ Good d m ⊕ Bad d m := by
  classical
  exact {
    toFun := fun f=>if h:(∑ i : Fin d,(f i).val)≤m*(d-1) then .inl ⟨f,h⟩ else .inr ⟨f,by omega⟩
    invFun := fun z=>z.elim Subtype.val Subtype.val
    left_inv := by intro f; dsimp; split_ifs <;> rfl
    right_inv := by intro z; cases z with
      | inl f => simp [f.prop]
      | inr f => simp [not_le.mpr f.prop] }

theorem ehr_formula (d m:ℕ) (hd:0<d) (hm:0<m) :
    Ehr d m=(m+1)^d-(m+d-1).choose d := by
  classical
  have hc : Nat.card (Cube d m)=(m+1)^d := by rw [Nat.card_eq_fintype_card,Fintype.card_fun]; simp
  have hsum:=Nat.card_congr (cubeSplit d m)
  rw [Nat.card_sum,hc] at hsum
  have hb:=Nat.card_congr (badBound d m hd hm)
  rw [bound_card,Fintype.card_fin,show m-1+d=m+d-1 by omega] at hb
  unfold Ehr
  rw [Nat.card_congr (latticeGood d m hd hm)]
  omega

end CPPGeometric
