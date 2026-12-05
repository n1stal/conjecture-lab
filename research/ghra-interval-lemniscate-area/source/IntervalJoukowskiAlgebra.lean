module
public import IntervalBase
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace GhRaInterval2026
open Polynomial Finset Complex
open scoped BigOperators Classical
set_option maxHeartbeats 400000

/-- The exterior Joukowski coordinate (with the sign convenient for the
ascending left-endpoint root list). The reciprocal quadratic always
has a nonzero root of norm at least one. -/
theorem exists_joukowski (z:ℂ) :
    ∃ u:ℂ,u≠0 ∧ 1≤‖u‖ ∧ z=-(u+u⁻¹):=by
  obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq (z^2-4) (n:=2) (by omega)
  let u:ℂ:=(-z+s)/2
  have hq:u^2+z*u+1=0:=by
    calc
      _=(s^2-z^2+4)/4:=by dsimp [u]; ring
      _=0:=by rw [hs]; ring
  have hu:u≠0:=by intro h; rw [h] at hq; norm_num at hq
  have hz:z=-(u+u⁻¹):=by
    apply mul_right_cancel₀ hu
    calc
      z*u=(u^2+z*u+1)-(u^2+1):=by ring
      _=-(u^2+1):=by rw [hq,zero_sub]
      _=-(u+u⁻¹)*u:=by
        rw [neg_mul,add_mul,inv_mul_cancel₀ hu]
        ring
  by_cases h:1≤‖u‖
  · exact ⟨u,hu,h,hz⟩
  · refine ⟨u⁻¹,inv_ne_zero hu,?_,?_⟩
    · rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hu)).2 (le_of_not_ge h)
    · simpa [add_comm] using hz

lemma intervalQ_eval_recurrence (n:ℕ)(z:ℂ) :
    (intervalQ (n+2)).eval z=z*(intervalQ (n+1)).eval z-(intervalQ n).eval z:=by
  unfold intervalQ
  rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by push_cast <;> rfl,
    Polynomial.Chebyshev.T_add_two]
  push_cast
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat]
  ring

lemma intervalQ_eval_zero (z:ℂ) : (intervalQ 0).eval z=2:=by
  simp [intervalQ]
lemma intervalQ_eval_one (z:ℂ) : (intervalQ 1).eval z=z:=by
  norm_num [intervalQ,Polynomial.eval_comp] <;> ring

/-- Exact algebraic Chebyshev identity; no branch of the square root is
assumed, and the norm condition is unnecessary here. -/
theorem intervalQ_eval_joukowski (n:ℕ){z u:ℂ}
    (hu:u≠0)(hz:z=-(u+u⁻¹)):
    (intervalQ n).eval z=(-1:ℂ)^n*(u^n+(u⁻¹)^n):=by
  let v:=u⁻¹
  let F:ℕ→ℂ:=fun j=>(-1:ℂ)^j*(u^j+v^j)
  have huv:u*v=1:=mul_inv_cancel₀ hu
  have hz':z=-(u+v):=hz
  have hrec (j:ℕ): z*F (j+1)-F j=F (j+2):=by
    have hcross:(u+v)*(u^j*u+v^j*v)-(u^j+v^j)=u^j*u^2+v^j*v^2:=by
      calc
        _=u^j*u^2+v^j*v^2+(u*v)*(u^j+v^j)-(u^j+v^j):=by ring
        _=_:=by rw [huv]; ring
    calc
      _=(-1:ℂ)^j*((u+v)*(u^j*u+v^j*v)-(u^j+v^j)):=by
        simp only [F,pow_succ,hz']; ring
      _=(-1:ℂ)^j*(u^j*u^2+v^j*v^2):=by rw [hcross]
      _=F (j+2):=by simp only [F,pow_add]; norm_num <;> ring
  have hp:∀j:ℕ,(intervalQ j).eval z=F j ∧ (intervalQ (j+1)).eval z=F (j+1):=by
    intro j
    induction j with
    | zero =>
      constructor
      · norm_num [intervalQ_eval_zero,F]
      · simpa [intervalQ_eval_one,F] using hz'
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      change (intervalQ (j+2)).eval z=F (j+2)
      rw [intervalQ_eval_recurrence,ih.1,ih.2,hrec]
  exact (hp n).1

#print axioms exists_joukowski
#print axioms intervalQ_eval_joukowski
end GhRaInterval2026
