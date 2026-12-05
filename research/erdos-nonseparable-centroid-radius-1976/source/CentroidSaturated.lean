module
public import CentroidSaturatedODE

@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial

/-- Literal equality in the saturated real extremal problem: the centered
interval is symmetric, the endpoint radius is sharp, and the scaled polynomial
is exactly the first-kind Chebyshev polynomial. -/
theorem saturated_real_chebyshev {n : ℕ} (hn : 2≤n) (q : ℝ[X])
    (hm : q.Monic) (hd : q.natDegree=n) (hcenter : q.coeff (n-1)=0)
    (a b : ℝ) (hab:a<b) (hA:q.eval a=(-1:ℝ)^n) (hB:q.eval b=1)
    (c : Fin (n-1)→ℝ) (hc : StrictMono c)
    (hcInside : ∀i,a<c i ∧ c i<b)
    (hderiv : ∀i,q.derivative.eval (c i)=0) (hsat : ∀i, |q.eval (c i)| = 1)
    (hbpos:0<b) :
    a = -b ∧ b^n=(2:ℝ)^(n-1) ∧
      q.comp (C b*X)=Polynomial.Chebyshev.T ℝ (n:ℤ) := by
  obtain ⟨ha,hfac⟩ := saturated_factor hn q hm hd hcenter a b hab hA hB c hc hcInside hderiv hsat
  have hq : q.derivative≠0 := derivative_ne_zero.mpr (by omega)
  have he := saturated_ode q n b hq hfac
  have hscale := scale_saturated_ode q n b he
  let P:=q.comp (C b*X)
  have hPn : P.natDegree=n := by
    change (q.comp (C b*X)).natDegree=n
    rw [natDegree_comp,hd,natDegree_C_mul_X b hbpos.ne',mul_one]
  have hEval : P.eval 1=1 := by simp [P,eval_comp,hB]
  have hEq := ode_eq_cheb (show 0<n by omega) P hPn hscale hEval
  have hqtop : q.coeff n=1 := by rw [←hd,hm.coeff_natDegree]
  have htop : P.coeff n=b^n := by
    change (q.comp (C b*X)).coeff n=b^n
    rw [comp_C_mul_X_coeff,hqtop,one_mul]
  have hTtop : (Polynomial.Chebyshev.T ℝ (n:ℤ)).coeff n=(2:ℝ)^(n-1) := by
    let T:=Polynomial.Chebyshev.T ℝ (n:ℤ)
    have ht:T.natDegree=n:=by simp [T]
    change T.coeff n=(2:ℝ)^(n-1)
    calc
      _=T.coeff T.natDegree:=congrArg T.coeff ht.symm
      _=_:=by rw [coeff_natDegree];simp [T]
  rw [hEq,hTtop] at htop
  exact ⟨ha,htop.symm,hEq⟩

theorem saturated_real_radius {n : ℕ} (hn : 2≤n) (q : ℝ[X])
    (hm : q.Monic) (hd : q.natDegree=n) (hcenter : q.coeff (n-1)=0)
    (a b : ℝ) (hab:a<b) (hA:q.eval a=(-1:ℝ)^n) (hB:q.eval b=1)
    (c : Fin (n-1)→ℝ) (hc : StrictMono c)
    (hcInside : ∀i,a<c i ∧ c i<b)
    (hderiv : ∀i,q.derivative.eval (c i)=0) (hsat : ∀i, |q.eval (c i)| = 1)
    (hbpos:0<b) : a = -b ∧ b^n=(2:ℝ)^(n-1) := by
  obtain ⟨ha,hb,_⟩ := saturated_real_chebyshev hn q hm hd hcenter a b hab hA hB c hc hcInside hderiv hsat hbpos
  exact ⟨ha,hb⟩

end Erdos1976Centroid
