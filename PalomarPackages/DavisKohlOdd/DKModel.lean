module
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace DK
open Finset BigOperators
def nxt {n:ℕ} : Fin n ≃ Fin n := finRotate n
def prv {n:ℕ} : Fin n ≃ Fin n := (nxt (n:=n)).symm
@[simp] theorem nxt_prv {n:ℕ} (i:Fin n) : nxt (prv i)=i := Equiv.apply_symm_apply _ _
@[simp] theorem prv_nxt {n:ℕ} (i:Fin n) : prv (nxt i)=i := Equiv.symm_apply_apply _ _
lemma nxt_iterate {n:ℕ} [NeZero n] (i j:Fin n) :
    ∃ k:ℕ, (nxt (n:=n))^[k] i=j := by
  refine ⟨(j-i).val,?_⟩
  have h:=congrArg (fun f:Fin n→Fin n=>f i) (finCycle_eq_finRotate_iterate (k:=j-i))
  simpa [nxt,finCycle_apply,add_comm,sub_add_cancel] using h.symm
lemma all_of_nxt {n:ℕ} [NeZero n] {P:Fin n→Prop}
    (hstep:∀ i,P i→P (nxt i)) (h:∃ i,P i) : ∀ j,P j := by
  obtain ⟨i,hi⟩:=h
  intro j
  obtain ⟨k,hk⟩:=nxt_iterate i j
  rw [←hk]
  clear hk j
  induction k with
  | zero=>exact hi
  | succ k ih=>rw [Function.iterate_succ_apply'];exact hstep _ ih
lemma all_of_prv {n:ℕ} [NeZero n] {P:Fin n→Prop}
    (hstep:∀ i,P i→P (prv i)) (h:∃ i,P i) : ∀ j,P j := by
  by_contra! hh
  have hab:∀ i,¬P i→¬P (nxt i):=by
    intro i hi h'
    exact hi (by simpa using hstep (nxt i) h')
  have hbad:=all_of_nxt hab hh
  obtain ⟨i,hi⟩:=h
  exact hbad i hi
def cyclic {n:ℕ} (x d:Fin n→ℝ) : Prop :=
  ∀ i,d i=max 0 (x i-d (prv i))
def feasible {n:ℕ} (t:ℝ) (x:Fin n→ℝ) : Prop :=
  ∃ a b:Fin n→ℝ, (∀ i,0≤a i ∧ 0≤b i) ∧
    (∀ i,x i=a (prv i)+a i+b i) ∧ (∑ i,(a i+b i))≤t
def walk {n:ℕ} (x:Fin n→ℝ) (seed:ℝ) : ℕ→ℝ
  | 0 => seed
  | k+1 => if h:k<n then max 0 (x ⟨k,h⟩-walk x seed k) else 0
lemma walk_succ {n:ℕ} (x:Fin n→ℝ) (seed:ℝ) {k:ℕ} (hk:k<n) :
    walk x seed (k+1)=max 0 (x ⟨k,hk⟩-walk x seed k) := by simp [walk,hk]
lemma continuous_walk {n:ℕ} (x:Fin n→ℝ) (k:ℕ) :
    Continuous (fun s:ℝ=>walk x s k) := by
  induction k with
  | zero=>exact continuous_id
  | succ k ih =>
    by_cases h:k<n
    · simp only [walk_succ x _ h]
      exact continuous_const.max (continuous_const.sub ih)
    · simp [walk,h,continuous_const]
lemma walk_bounds {n:ℕ} (x:Fin n→ℝ) (M s:ℝ)
    (hM:0≤M) (hx:∀ i,x i≤M) (hs:0≤s ∧ s≤M) (k:ℕ) :
    0≤walk x s k ∧ walk x s k≤M := by
  induction k with
  | zero=>exact hs
  | succ k ih=>
    by_cases h:k<n
    · rw [walk_succ x s h]
      exact ⟨le_max_left _ _,max_le hM (by linarith [hx ⟨k,h⟩,ih.1])⟩
    · simp [walk,h,hM]
lemma fixed_seed {n:ℕ} (x:Fin n→ℝ) (M:ℝ)
    (hM:0≤M) (hx:∀ i,x i≤M) : ∃ s:ℝ,0≤s ∧ s≤M ∧ walk x s n=s := by
  let f:=fun s:ℝ=>walk x s n-s
  have hcont:Continuous f:=(continuous_walk x n).sub continuous_id
  have hf0:0≤f 0:=by simpa [f] using (walk_bounds x M 0 hM hx ⟨le_rfl,hM⟩ n).1
  have hfM:f M≤0:=by
    dsimp [f]
    linarith [(walk_bounds x M M hM hx ⟨hM,le_rfl⟩ n).2]
  have hh: (0:ℝ)∈Set.Icc (f M) (f 0):=⟨hfM,hf0⟩
  obtain ⟨s,hs,hf⟩:=(intermediate_value_Icc' hM hcont.continuousOn) hh
  exact ⟨s,hs.1,hs.2,by dsimp [f] at hf;linarith⟩
lemma prv_zero (n:ℕ) : prv (0:Fin (n+1))=Fin.last n := by
  apply (nxt (n:=n+1)).injective
  rw [nxt_prv]
  exact finRotate_last.symm
lemma cyclic_exists {n:ℕ} (x:Fin (n+1)→ℝ) (hx:∀ i,0≤x i) :
    ∃ d:Fin (n+1)→ℝ,cyclic x d := by
  let M:=∑ i,x i
  have hM:0≤M:=sum_nonneg (fun i _=>hx i)
  have hxb:∀ i,x i≤M:=fun i=>single_le_sum (fun j _=>hx j) (mem_univ i)
  obtain ⟨s,hs1,hs2,hfixed⟩:=fixed_seed x M hM hxb
  let d:=fun i:Fin (n+1)=>walk x s (i.val+1)
  refine ⟨d,?_⟩
  intro i
  change walk x s (i.val+1)=max 0 (x i-walk x s ((prv i).val+1))
  rw [walk_succ x s i.isLt]
  congr 1
  by_cases h:i=0
  · subst i
    rw [prv_zero]
    rw [Fin.val_last,hfixed]
    rfl
  · have hv:=coe_finRotate_symm_of_ne_zero h
    change (prv i).val=i.val-1 at hv
    have he:(prv i).val+1=i.val:=by
      have hh:i.val≠0:=fun e=>h (Fin.ext e)
      omega
    rw [he]
end DK
