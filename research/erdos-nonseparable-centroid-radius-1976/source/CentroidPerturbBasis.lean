module
public import CentroidBase
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

private def lagBasis {n : ℕ} (c : Fin (n-1)→ℝ) (i : Fin (n-1)) : ℝ[X] :=
  Lagrange.basis Finset.univ c i

private theorem lagDegree {n : ℕ} (c : Fin (n-1)→ℝ) (hc : StrictMono c) (i : Fin (n-1)) :
    (lagBasis c i).natDegree≤n-2 := by
  unfold lagBasis
  rw [Lagrange.natDegree_basis hc.injective.injOn (Finset.mem_univ i)]
  simp <;> omega

private theorem lagEval {n : ℕ} (c : Fin (n-1)→ℝ) (hc : StrictMono c)
    (i j : Fin (n-1)) :
    (lagBasis c i).eval (c j) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simp [lagBasis,hc.injective.injOn]
  · simp [lagBasis,h,Lagrange.eval_basis_of_ne h (Finset.mem_univ j)]

private theorem lag_sign {n : ℕ} (c : Fin (n-1)→ℝ) (hc : StrictMono c)
    (b : ℝ) (hcb : ∀j,c j<b) (i:Fin (n-1)) :
    0<(-1:ℝ)^(n-2-i.val)*(lagBasis c i).eval b := by
  let S := (Finset.univ : Finset (Fin (n-1))).erase i
  let e (j : Fin (n-1)) : ℝ := if i<j then -1 else 1
  let F (j : Fin (n-1)) : ℝ := (c i-c j)⁻¹*(b-c j)
  have hs : ∀j∈S, 0<e j*F j := by
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hji with hlt|hgt
    · have hci : 0<c i-c j := sub_pos.mpr (hc hlt)
      have hf : 0<F j := mul_pos (inv_pos.mpr hci) (sub_pos.mpr (hcb j))
      simp [e,not_lt_of_ge hlt.le,hf]
    · have hci : c i-c j<0 := sub_neg.mpr (hc hgt)
      have hf : F j<0 := mul_neg_of_neg_of_pos (inv_neg''.mpr hci) (sub_pos.mpr (hcb j))
      simp [e,hgt,hf]
  have hpos : 0<∏j∈S,e j*F j := Finset.prod_pos hs
  rw [Finset.prod_mul_distrib] at hpos
  have hFilter : S.filter (fun j => i<j)=Finset.Ioi i := by
    ext j
    simp only [S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Ioi]
    exact ⟨fun h=>h.2,fun h=>⟨h.ne',h⟩⟩
  have he : (∏j∈S,e j)=(-1:ℝ)^(n-2-i.val) := by
    unfold e
    rw [Finset.prod_ite,hFilter]
    simp [Fin.card_Ioi] <;> (congr 1 <;> omega)
  have hF : (∏j∈S,F j)=(lagBasis c i).eval b := by
    simp [lagBasis,Lagrange.basis,Lagrange.basisDivisor,Polynomial.eval_prod,S,F]
  rwa [he,hF] at hpos

theorem inward_perturbation {n : ℕ} (hn : 2≤n) (q:ℝ[X])
    (c : Fin (n-1)→ℝ) (hc : StrictMono c) (b : ℝ) (hcb : ∀j,c j<b)
    (hcsign : ∀j,0<(-1:ℝ)^(n-1-j.val)*q.eval (c j))
    (i:Fin (n-1)) :
    ∃h : ℝ[X],h.natDegree≤n-2 ∧ h.eval b<0 ∧
      ∀j,j≠i→q.eval (c j)*h.eval (c j)<0 := by
  classical
  have hp : n-1-i.val=(n-2-i.val)+1 := by have := i.isLt; omega
  let s : ℝ := (-1:ℝ)^(n-2-i.val)
  have hss : s*s=1 := by unfold s; rw [←mul_pow]; norm_num
  have hql : 0< -s*q.eval (c i) := by
    have hs0 := hcsign i
    rw [hp,pow_succ] at hs0
    change 0 < -s*q.eval (c i)
    simpa only [mul_neg_one] using hs0
  have hbl : 0<s*(lagBasis c i).eval b := lag_sign c hc b hcb i
  have hqb : q.eval (c i)*(lagBasis c i).eval b<0 := by
    have h := mul_pos hql hbl
    have heq : (-s*q.eval (c i))*(s*(lagBasis c i).eval b)=
        -(q.eval (c i)*(lagBasis c i).eval b) := by
      calc
        _= -(s*s)*(q.eval (c i)*(lagBasis c i).eval b) := by ring
        _= _ := by rw [hss]; ring
    rw [heq] at h
    linarith
  let p := C (q.eval (c i))*lagBasis c i
  let r := ∑j∈(Finset.univ : Finset (Fin (n-1))).erase i,
      C (q.eval (c j))*lagBasis c j
  have hpdeg : p.natDegree≤n-2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (lagDegree c hc i)
  have hrdeg : r.natDegree≤n-2 := by
    unfold r
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_le _ _).trans (lagDegree c hc j)
  have hpneg : p.eval b<0 := by simpa [p] using hqb
  have hcont : Continuous (fun δ:ℝ => p.eval b-δ*r.eval b) := by fun_prop
  have hopen : IsOpen {δ:ℝ | p.eval b-δ*r.eval b<0} :=
    isOpen_lt hcont continuous_const
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hpneg)
  let δ : ℝ := d/2
  have hdpos : 0<δ := by dsimp [δ]; linarith
  have hδball : δ∈Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hdpos]
    dsimp [δ]; linarith
  let h := p-C δ*r
  refine ⟨h,?_,?_,?_⟩
  · exact (Polynomial.natDegree_sub_le_of_le hpdeg
      ((Polynomial.natDegree_C_mul_le _ _).trans hrdeg)).trans (max_self _).le
  · simpa [h] using hball hδball
  · intro j hji
    have hj : j∈(Finset.univ : Finset (Fin (n-1))).erase i :=
      Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩
    have hpj : p.eval (c j)=0 := by
      simp [p,lagEval c hc i j,hji.symm]
    have hrj : r.eval (c j)=q.eval (c j) := by
      unfold r
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single_of_mem j hj]
      · simp [lagEval c hc]
      · intro k hk hkj
        simp [lagEval c hc,hkj]
    have hne : q.eval (c j)≠0 := by
      intro hz
      have hh:=hcsign j
      rw [hz,mul_zero] at hh
      exact (lt_irrefl _ hh)
    have hsq : 0<(q.eval (c j))^2 := sq_pos_of_ne_zero hne
    have hh : h.eval (c j)= -δ*q.eval (c j) := by simp [h,hpj,hrj]
    rw [hh]
    have hp := mul_pos hdpos hsq
    nlinarith

end Erdos1976Centroid
