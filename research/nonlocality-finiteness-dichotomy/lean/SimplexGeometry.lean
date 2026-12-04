module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
namespace SimplexQuantum
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Ordinary real dot product in finite-dimensional Euclidean coordinates. -/
def rdot {I:Type} [Fintype I] (u v:I→ℝ) : ℝ := ∑ i,u i*v i

lemma rdot_comm {I:Type} [Fintype I](u v:I→ℝ) : rdot u v=rdot v u := by
  unfold rdot
  apply Finset.sum_congr rfl
  intro i hi; ring

def delta {n:ℕ}(i j:Fin n) : ℝ := if i=j then 1 else 0

lemma delta_sum {n:ℕ}(i:Fin n) : ∑ j,delta i j=1 := by
  simp [delta]

lemma delta_product {n:ℕ}(i j:Fin n) : ∑ z,delta i z*delta j z=delta i j := by
  rw [Finset.sum_eq_single i]
  · by_cases h:i=j <;> simp [delta,h,eq_comm]
  · intro z hz hne
    simp [delta,Ne.symm hne]
  · simp

def c (n:ℕ):ℝ := Real.sqrt ((n:ℝ)+1)
def a (n:ℕ):ℝ := -(1+c n)/(n:ℝ)

lemma c_sq (n:ℕ) : c n^2=(n:ℝ)+1 := by
  unfold c
  exact Real.sq_sqrt (by positivity)

lemma a_mul (n:ℕ)(hn:0<n) : (n:ℝ)*a n= -(1+c n) := by
  unfold a
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)] <;> ring

lemma a_cross (n:ℕ)(hn:0<n) : 2*c n*a n+(n:ℝ)*(a n)^2= -1 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n:ℝ)≠0)
  calc
    (n:ℝ)*(2*c n*a n+(n:ℝ)*(a n)^2) =
        ((n:ℝ)*a n+c n)^2-(c n)^2 := by ring
    _ = (n:ℝ)*(-1) := by rw [a_mul n hn,c_sq]; ring

/-- Explicit regular simplex with n+1 vectors in real dimension n.
This coordinate chart gives the same Gram as the standard zero-sum
simplex used by Harding--Jager--Smith (2005), Lemma 1. -/
def simplex {n:ℕ} : Fin (n+1)→Fin n→ℝ :=
  Fin.cases (fun _=>1) (fun i j=>c n*delta i j+a n)

lemma simplex_zero {n:ℕ}(j:Fin n) : simplex (0:Fin (n+1)) j=1 := rfl
lemma simplex_succ {n:ℕ}(i j:Fin n) : simplex i.succ j=c n*delta i j+a n := rfl

lemma simplex_succ_sum {n:ℕ}(i:Fin n) :
    ∑ z:Fin n,simplex i.succ z=c n+(n:ℝ)*a n := by
  simp_rw [simplex_succ,Finset.sum_add_distrib,←Finset.mul_sum,delta_sum,mul_one]
  simp [Finset.sum_const,nsmul_eq_mul]

lemma dot_succ_succ {n:ℕ}(i j:Fin n) :
    rdot (simplex i.succ) (simplex j.succ)=
      (c n)^2*delta i j+2*c n*a n+(n:ℝ)*(a n)^2 := by
  unfold rdot
  calc
    _ = ∑ z:Fin n,((c n)^2*(delta i z*delta j z)+
       (c n*a n)*delta i z+(c n*a n)*delta j z+(a n)^2) := by
      apply Finset.sum_congr rfl
      intro z hz; rw [simplex_succ,simplex_succ]; ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,delta_product,delta_sum,mul_one]
      simp [Finset.sum_const,nsmul_eq_mul]
      ring

/-- Exact Gram: norm squared n, every distinct pair inner product -1. -/
theorem simplex_gram {n:ℕ}(hn:0<n)(i j:Fin (n+1)) :
    rdot (simplex i) (simplex j)=if i=j then (n:ℝ) else -1 := by
  refine Fin.cases ?_ (fun i=>?_) i
  · refine Fin.cases ?_ (fun j=>?_) j
    · simp [rdot,simplex_zero,Finset.sum_const,nsmul_eq_mul]
    · simp only [rdot,simplex_zero,one_mul,Ne.symm (Fin.succ_ne_zero j),ite_false]
      rw [simplex_succ_sum,a_mul n hn]
      ring
  · refine Fin.cases ?_ (fun j=>?_) j
    · rw [rdot_comm]
      simp only [rdot,simplex_zero,one_mul,Fin.succ_ne_zero,ite_false]
      rw [simplex_succ_sum,a_mul n hn]
      ring
    · rw [dot_succ_succ]
      have he:=a_cross n hn
      rw [show (c n)^2*delta i j+2*c n*a n+(n:ℝ)*(a n)^2=
        (c n)^2*delta i j+(2*c n*a n+(n:ℝ)*(a n)^2) by ring,he,c_sq]
      by_cases h:i=j <;> simp [delta,h]

abbrev Coord (n:ℕ) := Bool×Fin n
abbrev Context (n:ℕ) := Fin (n+1)×Fin (n+1)
abbrev Ray (n:ℕ) := Bool×Fin (n+1)×Fin (n+1)

/-- s and t live in the two orthogonal real n-dimensional coordinate
blocks. u_{ij}=(s_i/sqrt(n),t_j), v_{ij}=(s_i,-t_j/sqrt(n)).
The projective context design below is due to Harding--Jager--Smith. -/
def scale (n:ℕ):ℝ := (Real.sqrt (n:ℝ))⁻¹

lemma scale_sq {n:ℕ}(hn:0<n) : (scale n)^2=(n:ℝ)⁻¹ := by
  unfold scale
  rw [inv_pow,Real.sq_sqrt (by positivity)]

lemma scale_norm {n:ℕ}(hn:0<n) : (scale n)^2*(n:ℝ)=1 := by
  rw [scale_sq hn]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

def rayVector {n:ℕ}(l:Ray n)(z:Coord n):ℝ :=
  if l.1 then
    if z.1 then -scale n*simplex l.2.2 z.2 else simplex l.2.1 z.2
  else
    if z.1 then simplex l.2.2 z.2 else scale n*simplex l.2.1 z.2

lemma dot_uu {n:ℕ}(i j k l:Fin (n+1)) :
    rdot (rayVector (false,i,j)) (rayVector (false,k,l)) =
      (scale n)^2*rdot (simplex i) (simplex k)+
        rdot (simplex j) (simplex l) := by
  unfold rdot
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,rayVector,Prod.fst,Prod.snd,
    Bool.false_eq_true,ite_false,ite_true]
  have h : (∑ z:Fin n,scale n*simplex i z*(scale n*simplex k z))=
      (scale n)^2*∑ z:Fin n,simplex i z*simplex k z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z hz; ring
  rw [h]; ring

lemma dot_vv {n:ℕ}(i j k l:Fin (n+1)) :
    rdot (rayVector (true,i,j)) (rayVector (true,k,l)) =
      rdot (simplex i) (simplex k)+(scale n)^2*
        rdot (simplex j) (simplex l) := by
  unfold rdot
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,rayVector,Prod.fst,Prod.snd,
    Bool.false_eq_true,ite_false,ite_true]
  have h : (∑ z:Fin n,-scale n*simplex j z*(-scale n*simplex l z))=
      (scale n)^2*∑ z:Fin n,simplex j z*simplex l z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z hz; ring
  rw [h]; ring

lemma dot_uv {n:ℕ}(i j k l:Fin (n+1)) :
    rdot (rayVector (false,i,j)) (rayVector (true,k,l)) =
      scale n*(rdot (simplex i) (simplex k)-rdot (simplex j) (simplex l)) := by
  unfold rdot
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,rayVector,Prod.fst,Prod.snd,
    Bool.false_eq_true,ite_false,ite_true]
  rw [mul_sub,Finset.mul_sum,Finset.mul_sum,sub_eq_add_neg,←Finset.sum_neg_distrib]
  conv_lhs => rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro z hz <;> ring

theorem ray_norm {n:ℕ}(hn:0<n)(r:Ray n) :
    rdot (rayVector r) (rayVector r)=(n:ℝ)+1 := by
  rcases r with ⟨b,i,j⟩
  cases b
  · rw [dot_uu,simplex_gram hn,simplex_gram hn]
    simp only [ite_true]
    rw [scale_norm hn]; ring
  · rw [dot_vv,simplex_gram hn,simplex_gram hn]
    simp only [ite_true]
    rw [scale_norm hn]

/-- Context (i,j) contains u_{ik} for k≠j and v_{mj} for m≠i,
each enumerated by the ordinary skip-index bijection. -/
def basisLabel {n:ℕ}(g:Context n)(b:Coord n) : Ray n :=
  if b.1 then (true,g.1.succAbove b.2,g.2)
    else (false,g.1,g.2.succAbove b.2)

theorem basisLabel_onto {n:ℕ}(hn:0<n)(r:Ray n) :
    ∃ z:Context n×Coord n,basisLabel z.1 z.2=r := by
  rcases r with ⟨b,i,j⟩
  have hcard : 1<Fintype.card (Fin (n+1)) := by simp; omega
  cases b
  · obtain ⟨q,hq⟩ := Fintype.exists_ne_of_one_lt_card hcard j
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hq.symm
    exact ⟨⟨(i,q),(false,k)⟩,by simp [basisLabel,hk]⟩
  · obtain ⟨q,hq⟩ := Fintype.exists_ne_of_one_lt_card hcard i
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hq.symm
    exact ⟨⟨(q,j),(true,k)⟩,by simp [basisLabel,hk]⟩

/-- Each context is a literal orthogonal basis of the actual 2n
dimensional Hilbert space after normalizing the rays by sqrt(n+1). -/
theorem basis_orth {n:ℕ}(hn:0<n)(g:Context n)(u v:Coord n) :
    rdot (rayVector (basisLabel g u)) (rayVector (basisLabel g v))=
      if u=v then (n:ℝ)+1 else 0 := by
  rcases u with ⟨bu,i⟩
  rcases v with ⟨bv,j⟩
  cases bu <;> cases bv
  · simp only [basisLabel,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false]
    rw [dot_uu,simplex_gram hn,simplex_gram hn]
    simp only [ite_true]
    rw [scale_norm hn]
    by_cases h:i=j
    · subst j; simp; ring
    · have hne : g.2.succAbove i≠g.2.succAbove j :=
        fun he=>h (Fin.succAbove_right_injective he)
      simp [h,hne]
  · simp only [basisLabel,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false,ite_true]
    rw [dot_uv,simplex_gram hn,simplex_gram hn]
    simp [Fin.ne_succAbove,Fin.succAbove_ne]
  · rw [rdot_comm]
    simp only [basisLabel,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false,ite_true]
    rw [dot_uv,simplex_gram hn,simplex_gram hn]
    simp [Fin.ne_succAbove,Fin.succAbove_ne]
  · simp only [basisLabel,Prod.fst,Prod.snd,ite_true]
    rw [dot_vv,simplex_gram hn,simplex_gram hn]
    simp only [ite_true]
    rw [scale_norm hn]
    by_cases h:i=j
    · subst j; simp
    · have hne : g.1.succAbove i≠g.1.succAbove j :=
        fun he=>h (Fin.succAbove_right_injective he)
      simp [h,hne]

lemma skip_sum {n:ℕ}(f:Fin (n+1)→ℝ) :
    (∑ j:Fin (n+1),∑ k:Fin n,f (j.succAbove k))=
      (n:ℝ)*∑ j,f j := by
  have h (j:Fin (n+1)) :
      (∑ k:Fin n,f (j.succAbove k))=∑ k:Fin (n+1),f k-f j := by
    linarith [Fin.sum_univ_succAbove f j]
  simp_rw [h,Finset.sum_sub_distrib]
  simp [Finset.sum_const,nsmul_eq_mul]
  ring

/-- Exact incidence regularity: every labelled ray occurs n times,
and there are (n+1)^2 contexts. No distinctness assumption between
different labels as rays is needed in this counting identity. -/
theorem incidence_count {n:ℕ}(w:Ray n→ℝ) :
    (∑ g:Context n,∑ b:Coord n,w (basisLabel g b))=
       (n:ℝ)*∑ r:Ray n,w r := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,basisLabel,Prod.fst,Prod.snd,
    Bool.false_eq_true,ite_false,ite_true]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ i:Fin (n+1),∑ j:Fin (n+1),∑ k:Fin n,w (false,i,j.succAbove k))=
      (n:ℝ)*∑ i:Fin (n+1),∑ j:Fin (n+1),w (false,i,j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact skip_sum (fun j=>w (false,i,j))
  have h2 : (∑ i:Fin (n+1),∑ j:Fin (n+1),∑ k:Fin n,w (true,i.succAbove k,j))=
      (n:ℝ)*∑ i:Fin (n+1),∑ j:Fin (n+1),w (true,i,j) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    calc
      _ = ∑ j:Fin (n+1),(n:ℝ)*∑ i:Fin (n+1),w (true,i,j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact skip_sum (fun i=>w (true,i,j))
      _ = _ := by simp_rw [←Finset.mul_sum]; rw [Finset.sum_comm]
  rw [h1,h2]
  ring

#print axioms simplex_gram
#print axioms basis_orth
#print axioms incidence_count
end SimplexQuantum
