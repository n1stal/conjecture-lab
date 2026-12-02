module
public import FKMRoot
public import FKMModel
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section
namespace FKM
open Finset Polynomial FMPCoproduct FMPAlgebra
noncomputable section

theorem term_eval {L:ℕ} (a:Fin (L+1)→ℕ) (x:ℚ) :
    (termPoly a).eval x= ∏ i:Fin (L+1),(x+(i.val:ℚ))^(a i) := by
  unfold termPoly
  change (evalRingHom x) _=_
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  simp

theorem signed_eval_positive {L n:ℕ} {a:Fin (L+1)→ℕ} (ha:∑ i,a i=n):
    0<(-1:ℚ)^n*(termPoly a).eval (-(L:ℚ)-1) := by
  rw [term_eval,←ha,←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro i _
  rw [←mul_pow]
  apply pow_pos
  have hi:i.val≤L:=by omega
  have hq:(i.val:ℚ)≤(L:ℚ):=by exact_mod_cast hi
  linarith

theorem eval_list_sum {L:ℕ} (terms:List (Fin (L+1)→ℕ)) (x:ℚ):
    (terms.map termPoly).sum.eval x=(terms.map (fun a=>(termPoly a).eval x)).sum := by
  induction terms with
  | nil => simp
  | cons a as ih => simp [ih]

theorem signed_eval_positive_list {L n:ℕ} {terms:List (Fin (L+1)→ℕ)}
    (hne:terms≠[]) (ha:∀ a∈terms,∑ i,a i=n):
    0<(-1:ℚ)^n*((terms.map termPoly).sum.eval (-(L:ℚ)-1)) := by
  induction terms with
  | nil => contradiction
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,eval_add,mul_add]
    have hA:=signed_eval_positive (ha a (by simp))
    by_cases he:as=[]
    · subst as; simpa using hA
    · have hB:=ih he (fun b hb=>ha b (List.mem_cons_of_mem a hb))
      exact add_pos hA hB

/-- A monic-product sum with shifts 0,...,L cannot have a root at
    −L−1 unless the polynomial is zero. -/
theorem no_fkm_of_root {P:ℚ[X]} {n L:ℕ}
    (hnz:P≠0) (hr:P.eval (-(L:ℚ)-1)=0): ¬HasFKM P n L := by
  rintro ⟨terms,ha,hP⟩
  have hne:terms≠[]:=by intro h;subst terms; simp_all
  have hp:=signed_eval_positive_list hne ha
  rw [←hP,hr,mul_zero] at hp
  exact (lt_irrefl 0) hp

theorem shape_poly_exists (S:SkewShape) : ∃ P:ℚ[X],S.IsOrderPolynomial P := by
  exact polynomial_exists (fun x y:ℕ×ℕ=>x≤y) S.cells

theorem shape_poly_eq (S:SkewShape) {P:ℚ[X]} (hP:S.IsOrderPolynomial P):
    P=op S.cells := by
  apply eval_nat_ext
  intro t
  exact (hP t).trans (omegaPoly_eval _ _ _).symm

def square (d:ℕ) (hd:0<d):SkewShape where
  rows:=d
  outer:=fun i=>if i<d then d else 0
  inner:=fun _=>0
  rows_pos:=hd
  outer_antitone:=by
    intro i j hij
    by_cases hj:j<d
    · have hi:i<d:=lt_of_le_of_lt hij hj
      simp [hi,hj]
    · simp [hj]
  inner_antitone:=by intro i j _;rfl
  outer_positive:=by intro i hi;simp [hi,hd]
  outer_zero:=by intro i hi;simp [Nat.not_lt.mpr hi]
  inner_le:=by intro i;simp

theorem square_cells (d:ℕ) (hd:0<d) :
    (square d hd).cells = (range d).product (range d) := by
  ext ij
  rcases ij with ⟨i,j⟩
  by_cases hi:i<d <;> simp [SkewShape.cells,square,hd,hi]

theorem square_width (d:ℕ) (hd:0<d): (square d hd).outer 0=d := by
  simp [square,hd]

theorem square_card (d:ℕ) (hd:0<d):(square d hd).cells.card=d*d := by
  simp [square_cells]

/-- A maximal chain starts along the first row and proceeds down the
    last column. This gives any desired initial length ≤ 2d−1. -/
def rectChain (d r:ℕ) (i:Fin (r+1)):ℕ×ℕ :=
  if i.val<d then (0,i.val) else (i.val-d+1,d-1)

theorem rectChain_strict {d r:ℕ} (hd:0<d) :
    StrictMono (rectChain d r) := by
  intro i j hij
  have hh:i.val<j.val:=hij
  unfold rectChain
  split <;> split
  · exact lt_of_le_of_ne ⟨le_rfl,hh.le⟩ (by simp;omega)
  · rename_i hi hj
    apply lt_of_le_of_ne
    · exact ⟨by omega,by omega⟩
    · simp
  · omega
  · exact lt_of_le_of_ne ⟨by omega,le_rfl⟩ (by simp;omega)

theorem rectChain_mem {d r:ℕ} (hd:0<d) (hr:r+1≤2*d-1) (i:Fin (r+1)):
    rectChain d r i ∈ (square d hd).cells := by
  rw [square_cells]
  unfold rectChain
  split <;> simp <;> omega

theorem square_obstruction {d L:ℕ} (hd:0<d) (hL:L+2≤2*d-1)
    {P:ℚ[X]} (hP:(square d hd).IsOrderPolynomial P):
    ¬HasFKM (C ((square d hd).cells.card.factorial:ℚ)*P) (square d hd).cells.card L := by
  rw [shape_poly_eq _ hP]
  apply no_fkm_of_root
  · apply mul_ne_zero
    · exact C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero _)
    · intro he
      have h:=omegaPoly_eval (fun x y:ℕ×ℕ=>x≤y) (square d hd).cells 1
      change (op (square d hd).cells).eval (1:ℚ) = _ at h
      rw [he,eval_zero,count_one] at h
      norm_num at h
  · rw [eval_mul,eval_C,show -(L:ℚ)-1= -((L+1:ℕ):ℚ) by push_cast;ring]
    rw [negative_root_of_chain (square d hd).cells (L+1) (rectChain d (L+1))
      (rectChain_strict hd) (rectChain_mem hd hL),mul_zero]

/-- Uniform obstruction: all d×d straight squares with d≥3 contradict
    the printed bound L=d, not merely one small case. -/
theorem square_counterexamples_core (d:ℕ) (hd:3≤d) :
    ∃ S:SkewShape, S.rows=d ∧ S.outer 0=d ∧
      ∃ P:ℚ[X], S.IsOrderPolynomial P ∧ ¬HasFKM (C (S.cells.card.factorial:ℚ)*P) S.cells.card d := by
  have hp:0<d:=by omega
  let S:=square d hp
  obtain ⟨P,hP⟩:=shape_poly_exists S
  exact ⟨S,rfl,square_width d hp,P,hP,square_obstruction hp (by omega) hP⟩

theorem conjecture_6_9_false_core : ¬Conjecture_6_9 := by
  intro h
  obtain ⟨S,hr,hw,P,hP,hno⟩:=square_counterexamples_core 3 (by decide)
  have hyes:=h S (by omega) P hP
  rw [hw] at hyes
  exact hno hyes

#print axioms square_obstruction
#print axioms square_counterexamples_core
#print axioms conjecture_6_9_false_core
end
end FKM
