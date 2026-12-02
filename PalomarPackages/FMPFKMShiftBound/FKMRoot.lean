module
public import FMPPosetPolynomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Preorder.Finite

@[expose] public section
namespace FKM
open Finset Polynomial FMPCoproduct FMPAlgebra
noncomputable section
variable {V:Type*} [DecidableEq V] [PartialOrder V]

abbrev op (U:Finset V) := omegaPoly (fun x y:V=>x≤y) U
abbrev ide (U:Finset V) := ideals (fun x y:V=>x≤y) U
abbrev ideal (U I:Finset V) := IsIdeal (fun x y:V=>x≤y) U I

theorem eval_step (U:Finset V) (x:ℚ) :
    (op U).eval (x+1) = ∑ I∈ide U,(op I).eval x := by
  have h : (op U).comp (X+C 1) = ∑ I∈ide U,op I := by
    apply eval_nat_ext
    intro t
    rw [eval_comp,eval_add,eval_X,eval_C,←Nat.cast_succ,omegaPoly_eval,Nat.succ_eq_add_one,count_add]
    simp only [count_one,mul_one]
    push_cast
    change _ = (evalRingHom (t:ℚ)) _
    rw [map_sum]
    exact sum_congr rfl (fun I _=> (omegaPoly_eval _ _ _).symm)
  have he := congrArg (eval x) h
  rw [eval_comp,eval_add,eval_X,eval_C] at he
  change _ = (evalRingHom x) _ at he
  rwa [map_sum] at he

def maxSet (U:Finset V) : Finset V := by
  classical
  exact U.filter (fun x=>∀ y∈U,x≤y→y=x)

theorem mem_maxSet {U:Finset V}{x:V} :
    x∈maxSet U ↔ x∈U ∧ ∀ y∈U,x≤y→y=x := by
  classical
  simp [maxSet]

theorem sdiff_maxIdeal {U A:Finset V} (hA:A⊆maxSet U) : ideal U (U\A) := by
  refine ⟨sdiff_subset,?_⟩
  intro x hx y hy hxy
  refine mem_sdiff.mpr ⟨hx,fun hxA=>?_⟩
  have h:= (mem_maxSet.mp (hA hxA)).2 y (mem_sdiff.mp hy).1 hxy
  exact (mem_sdiff.mp hy).2 (h ▸ hxA)

theorem ideal_iff {U A I:Finset V} (hA:A⊆maxSet U) :
    I ∈ ide (U\A) ↔ I∈ide U ∧ Disjoint I A := by
  rw [mem_ideals,mem_ideals]
  constructor
  · rintro ⟨hsub,hdown⟩
    refine ⟨⟨hsub.trans sdiff_subset,?_⟩,disjoint_left.mpr (fun x hxI hxA=>(mem_sdiff.mp (hsub hxI)).2 hxA)⟩
    intro x hx y hy hxy
    exact hdown x ((sdiff_maxIdeal hA).2 x hx y (hsub hy) hxy) y hy hxy
  · rintro ⟨⟨hsub,hdown⟩,hd⟩
    refine ⟨fun x hx=>mem_sdiff.mpr ⟨hsub hx,fun ha=>disjoint_left.mp hd hx ha⟩,?_⟩
    intro x hx y hy hxy
    exact hdown x (mem_sdiff.mp hx).1 y hy hxy

theorem max_subset_ideal {U I:Finset V} (hI:ideal U I) (h:maxSet U⊆I): I=U := by
  apply Subset.antisymm hI.1
  intro x hx
  obtain ⟨y,hxy,hy⟩:=U.exists_le_maximal hx
  have hm:y∈maxSet U := by
    apply mem_maxSet.mpr
    refine ⟨hy.1,?_⟩
    intro z hz hyz
    exact le_antisymm (hy.2 hz hyz) hyz
  exact hI.2 x hx y (h hm) hxy

omit [PartialOrder V] in
theorem altSum (S:Finset V):
    (∑ A∈S.powerset, (-1:ℚ)^A.card) = if S=∅ then 1 else 0 := by
  have h:=Finset.sum_powerset_neg_one_pow_card (x:=S)
  have h' := congrArg (fun z:ℤ=>(z:ℚ)) h
  push_cast at h'
  split <;> simp_all

theorem inversion (U:Finset V) (x:ℚ):
    (op U).eval (x-1) = ∑ A∈(maxSet U).powerset, (-1:ℚ)^A.card * (op (U\A)).eval x := by
  classical
  have hinner {A:Finset V} (hA:A∈(maxSet U).powerset) :
      (op (U\A)).eval x =
        ∑ I∈ide U, if Disjoint I A then (op I).eval (x-1) else 0 := by
    conv_lhs => rw [show x=x-1+1 by ring,eval_step]
    rw [←sum_filter]
    apply sum_congr _ (fun _ _=>rfl)
    ext I
    simp only [mem_filter]
    exact ideal_iff (mem_powerset.mp hA)
  symm
  calc
    _ = ∑ A∈(maxSet U).powerset, ∑ I∈ide U,
          (-1:ℚ)^A.card * (if Disjoint I A then (op I).eval (x-1) else 0) := by
      apply sum_congr rfl
      intro A hA
      rw [hinner hA,mul_sum]
    _ = ∑ I∈ide U,∑ A∈(maxSet U).powerset,
          (-1:ℚ)^A.card * (if Disjoint I A then (op I).eval (x-1) else 0) := sum_comm
    _ = ∑ I∈ide U, (if I=U then (op U).eval (x-1) else 0) := by
      apply sum_congr rfl
      intro I hI
      have heq : (maxSet U).powerset.filter (fun A=>Disjoint I A)=(maxSet U\I).powerset := by
        ext A
        simp only [mem_filter,mem_powerset]
        constructor
        · rintro ⟨hsub,hd⟩ x hx
          exact mem_sdiff.mpr ⟨hsub hx,fun hxi=>disjoint_left.mp hd hxi hx⟩
        · intro hsub
          exact ⟨fun a ha=>(mem_sdiff.mp (hsub ha)).1,disjoint_left.mpr
            (fun a hai ha=>(mem_sdiff.mp (hsub ha)).2 hai)⟩
      simp only [mul_ite,mul_zero,←sum_filter,heq,←sum_mul,altSum]
      by_cases hi:I=U
      · subst I
        have hm:maxSet U \ U = ∅ := sdiff_eq_empty_iff_subset.mpr
          (fun x hx=>(mem_maxSet.mp hx).1)
        simp [hm]
      · have hm:maxSet U\I ≠ ∅ := by
          intro h
          exact hi (max_subset_ideal ((mem_ideals _).mp hI) (sdiff_eq_empty_iff_subset.mp h))
        simp [hm,hi]
    _ = (op U).eval (x-1) := by
      rw [sum_ite_eq' _ U]
      simp [ideal_self]

/-- A chain of length r+1 cannot fit into r strict levels: this derives the
    corresponding negative root directly by finite ideal inversion. -/
theorem negative_root_of_chain (U:Finset V) (r:ℕ)
    (c:Fin (r+1)→V) (hstrict:StrictMono c) (hmem:∀ i,c i∈U):
    (op U).eval (-(r:ℚ))=0 := by
  induction r generalizing U with
  | zero =>
    rw [Nat.cast_zero,neg_zero,←coeff_zero_eq_eval_zero]
    exact (omegaPoly_const (fun x y:V=>x≤y) ⟨c 0,hmem 0⟩)
  | succ r ih =>
    rw [Nat.cast_succ,show -(↑r+1:ℚ)=-(r:ℚ)-1 by ring,inversion]
    apply sum_eq_zero
    intro A hA
    have hsub:= mem_powerset.mp hA
    have hremain (i:Fin (r+1)) : c i.castSucc ∈ U\A := by
      refine mem_sdiff.mpr ⟨hmem _,fun h=>?_⟩
      have hm:= (mem_maxSet.mp (hsub h)).2 (c i.succ) (hmem _) (hstrict (Fin.castSucc_lt_succ (i:=i))).le
      exact (hstrict (Fin.castSucc_lt_succ (i:=i))).ne hm.symm
    have hmon: StrictMono (fun i:Fin (r+1)=>c i.castSucc) :=
      hstrict.comp Fin.strictMono_castSucc
    rw [ih (U\A) (fun i=>c i.castSucc) hmon hremain,mul_zero]

#print axioms negative_root_of_chain
end
end FKM
