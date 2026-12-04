module
public import UnanimousNSCore
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
abbrev Op (H:Type*)[NormedAddCommGroup H][InnerProductSpace ℝ H] := H →ₗ[ℝ]H

/-- Actual commuting projective measurements, with normalized
state and the literal orthogonal projector equations. Tensor-local
PVMs are included; no dimension bound or finite matrix relaxation
is assumed. -/
structure PVMModel (H:Type*)[NormedAddCommGroup H][InnerProductSpace ℝ H](n k:ℕ) where
  psi:H
  unit:‖psi‖=1
  P:Fin n → Bool → Fin k → Op H
  sym:∀ i x a u v,⟪P i x a u,v⟫_ℝ=⟪u,P i x a v⟫_ℝ
  idem:∀ i x a v,P i x a (P i x a v)=P i x a v
  ortho:∀ i x a b,a≠b → ∀ v,P i x a (P i x b v)=0
  complete:∀ i x v,∑ a:Fin k,P i x a v=v
  commute:∀ i j, i≠j → ∀ x y a b v,
    P i x a (P j y b v)=P j y b (P i x a v)

def applyList {I:Type*}(A:I → Op H):List I → H → H
  | [],v => v
  | i::s,v => A i (applyList A s v)

lemma applyList_congr {I:Type*}(A B:I → Op H)(s:List I)(v:H)
    (h:∀ i∈s,A i=B i):
    applyList A s v=applyList B s v := by
  induction s with
  | nil => rfl
  | cons i s ih => 
    rw [applyList,applyList,h i (by simp),ih (fun j hj => h j (by simp [hj]))]

lemma applyList_map {I J:Type*}(A:J → Op H)(f:I → J)(s:List I)(v:H):
    applyList A (s.map f) v=applyList (fun i => A (f i)) s v := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [applyList,ih]

lemma applyList_com {I:Type*}(A:I → Op H)(T:Op H)(s:List I)
    (h:∀ i∈s,∀ v,T (A i v)=A i (T v))(v:H):
    T (applyList A s v)=applyList A s (T v) := by
  induction s with
  | nil => rfl
  | cons i s ih => 
    rw [applyList,applyList,h i (by simp),ih (fun j hj => h j (by simp [hj]))]

lemma applyList_erase {I:Type*}[DecidableEq I](A:I → Op H)
    (hcom:∀ i j,i≠j → ∀ v,A i (A j v)=A j (A i v))
    (s:List I)(i:I)(hi:i∈s)(v:H):
    applyList A s v=A i (applyList A (s.erase i) v) := by
  induction s with
  | nil => simp at hi
  | cons j s ih => 
    by_cases h:j=i
    · subst j;simp [applyList]
    · have hs:i∈s := by simpa [h,Ne.symm h] using hi
      have he:(j::s).erase i=j::s.erase i := List.erase_cons_tail (by simp [h,Ne.symm h])
      simp only [he,applyList]
      rw [ih hs,hcom j i h]

lemma applyList_sym {I:Type*}(A:I → Op H)
    (hsym:∀ i u v,⟪A i u,v⟫_ℝ=⟪u,A i v⟫_ℝ)
    (hcom:∀ i j,i≠j → ∀ v,A i (A j v)=A j (A i v))
    (s:List I)(hs:s.Nodup)(u v:H):
    ⟪applyList A s u,v⟫_ℝ=⟪u,applyList A s v⟫_ℝ := by
  induction s generalizing v with
  | nil => rfl
  | cons i s ih => 
    obtain ⟨hi,hs'⟩ := List.nodup_cons.mp hs
    simp only [applyList]
    rw [hsym,ih hs']
    have h := applyList_com A (A i) s
      (fun j hj => hcom i j (fun he => hi (he.symm▸hj))) v
    rw [←h]

lemma applyList_fixed {I:Type*}(A:I → Op H)(s:List I)(v:H)
    (hv:∀ i∈s,A i v=v):applyList A s v=v := by
  induction s with
  | nil => rfl
  | cons i s ih => 
    rw [applyList,ih (fun j hj => hv j (by simp [hj])),hv i (by simp)]

/-- Ordered application over all Fin n, used only to prove exact
normalization by iterated local projector completeness. -/
def applyAll (n:ℕ)(A:Fin n → Op H)(v:H):H := 
  match n with
  | 0 => v
  | n+1 => A 0 (applyAll n (fun i => A i.succ) v)

lemma applyList_ofFn {I:Type*}(A:I → Op H){n:ℕ}(f:Fin n → I)(v:H):
    applyList A (List.ofFn f) v=applyAll n (fun i => A (f i)) v := by
  induction n with
  | zero => simp [applyList,applyAll]
  | succ n ih => rw [List.ofFn_succ,applyList,applyAll,ih]

lemma applyAll_complete {n k:ℕ}(A:Fin n → Fin k → Op H)
    (hc:∀ i v,∑ a:Fin k,A i a v=v)(v:H):
    ∑ z:Word n k,applyAll n (fun i => A i (z i)) v=v := by
  induction n with
  | zero => simp [applyAll]
  | succ n ih => 
    calc
      _ = ∑ p:Fin k×Word n k,A 0 p.1 (applyAll n (fun i => A i.succ (p.2 i)) v)  := by
        symm
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ :Fin (n+1) => Fin k)) _ _
        intro p
        simp [applyAll,Fin.consEquiv]
      _ = ∑ a:Fin k,A 0 a (∑ z:Word n k,applyAll n (fun i => A i.succ (z i)) v)  := by
        rw [Fintype.sum_prod_type]
        simp_rw [map_sum]
      _ = v  := by rw [ih (fun i a => A i.succ a) (fun i v => hc i.succ v),hc]

def parties (n:ℕ):List (Fin n) := List.ofFn id
lemma parties_mem {n:ℕ}(i:Fin n):i∈parties n := by simp [parties]
lemma parties_nodup (n:ℕ):(parties n).Nodup := by
  unfold parties
  exact List.nodup_ofFn.mpr Function.injective_id

namespace PVMModel
variable {n k:ℕ}(Q:PVMModel H n k)

def ops (x:Input n)(z:Word n k)(i:Fin n):Op H := Q.P i (x i) (z i)
def event (x:Input n)(z:Word n k)(v:H):H := applyList (Q.ops x z) (parties n) v
def omitted (x:Input n)(z:Word n k)(i:Fin n)(v:H):H := 
  applyList (Q.ops x z) ((parties n).erase i) v
def prob (x:Input n)(z:Word n k):ℝ := ‖Q.event x z Q.psi‖^2

lemma event_omit (x:Input n)(z:Word n k)(i:Fin n)(v:H):
    Q.event x z v=Q.P i (x i) (z i) (Q.omitted x z i v) := by
  unfold event omitted
  exact applyList_erase (Q.ops x z) (fun i j h v => Q.commute i j h _ _ _ _ v)
    _ i (parties_mem i) v

lemma omit_update (x:Input n)(z:Word n k)(i:Fin n)(b:Bool)(a:Fin k)(v:H):
    Q.omitted (Function.update x i b) (Function.update z i a) i v=Q.omitted x z i v := by
  unfold omitted
  apply applyList_congr
  intro j hj
  have hji:j≠i := by
    intro h
    subst j
    exact ((parties_nodup n).not_mem_erase) hj
  simp [ops,Function.update_of_ne hji]

lemma event_range (x:Input n)(z:Word n k)(i:Fin n)(v:H):
    Q.P i (x i) (z i) (Q.event x z v)=Q.event x z v := by
  rw [Q.event_omit x z i v,Q.idem]

lemma event_other_zero (x:Input n)(z:Word n k)(i:Fin n)(a:Fin k)(ha:a≠z i)(v:H):
    Q.P i (x i) a (Q.event x z v)=0 := by
  rw [Q.event_omit x z i v,Q.ortho i (x i) a (z i) ha]

lemma event_sym (x:Input n)(z:Word n k)(u v:H):
    ⟪Q.event x z u,v⟫_ℝ=⟪u,Q.event x z v⟫_ℝ := 
  applyList_sym (Q.ops x z) (fun i u v => Q.sym i _ _ u v)
    (fun i j h v => Q.commute i j h _ _ _ _ v) _ (parties_nodup n) u v

lemma event_idem (x:Input n)(z:Word n k)(v:H):
    Q.event x z (Q.event x z v)=Q.event x z v := by
  unfold event
  change applyList (Q.ops x z) (parties n) (Q.event x z v)=Q.event x z v
  exact applyList_fixed _ _ _ (fun i _ => Q.event_range x z i v)

lemma event_inner (x:Input n)(z:Word n k)(v:H):
    ⟪v,Q.event x z v⟫_ℝ=‖Q.event x z v‖^2 := by
  rw [←real_inner_self_eq_norm_sq,Q.event_sym,Q.event_idem]

lemma proj_inner (i:Fin n)(x:Bool)(a:Fin k)(v:H):
    ⟪v,Q.P i x a v⟫_ℝ=‖Q.P i x a v‖^2 := by
  rw [←real_inner_self_eq_norm_sq,Q.sym,Q.idem]

lemma proj_contract (i:Fin n)(x:Bool)(a:Fin k)(v:H):
    ‖Q.P i x a v‖ ≤ ‖v‖ := by
  have h := real_inner_le_norm v (Q.P i x a v)
  rw [Q.proj_inner] at h
  by_contra h'
  push Not at h'
  have hp:0 < ‖Q.P i x a v‖ := lt_of_le_of_lt (norm_nonneg v) h'
  nlinarith

lemma proj_norm_sum (i:Fin n)(x:Bool)(v:H):
    ∑ a:Fin k,‖Q.P i x a v‖^2=‖v‖^2 := by
  simp_rw [←Q.proj_inner]
  rw [←inner_sum,Q.complete,real_inner_self_eq_norm_sq]

lemma prob_norm (x:Input n):∑ z:Word n k,Q.prob x z=1 := by
  unfold prob
  simp_rw [←Q.event_inner]
  rw [←inner_sum]
  have he:(∑ z:Word n k,Q.event x z Q.psi)=Q.psi := by
    unfold event parties
    simp_rw [applyList_ofFn]
    exact applyAll_complete (fun i a => Q.P i (x i) a) (fun i v => Q.complete i _ v) Q.psi
  rw [he,real_inner_self_eq_norm_sq,Q.unit,one_pow]

lemma prob_marginal (x:Input n)(z:Word n k)(i:Fin n)(b:Bool):
    (∑ a:Fin k,Q.prob (Function.update x i b) (Function.update z i a))=
      ‖Q.omitted x z i Q.psi‖^2 := by
  unfold prob
  simp_rw [Q.event_omit _ _ i,omit_update,Function.update_self]
  exact Q.proj_norm_sum i b _

def behavior:Behavior n k where
  prob := Q.prob
  nonneg x z := sq_nonneg _
  norm := Q.prob_norm
  ns i x z := by
    have he:Function.update x i (x i)=x := Function.update_eq_self _ _
    -- both updated input marginals equal the same omitted branch
    calc
      _ = ‖Q.omitted x z i Q.psi‖^2  := by
        rw [←Q.prob_marginal x z i (x i),he]
      _ = _  := by
        unfold flip
        exact (Q.prob_marginal x z i (!x i)).symm

end PVMModel
#print axioms PVMModel.prob_norm
#print axioms PVMModel.prob_marginal
end UnanimousNS
