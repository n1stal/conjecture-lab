module
public import FMPExterior
public import FMPBinomial
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Algebra.Basic
@[expose] public section
namespace FMPPolyRing
open Polynomial
open scoped BigOperators Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {A:Type*} [Ring A] [Algebra ℚ A]

def ev (x:ℚ) : A[X]→+*A :=
  Polynomial.eval₂RingHom' (RingHom.id A) (algebraMap ℚ A x)
    (fun a=>(Algebra.commutes x a).symm)

def embed (P:ℚ[X]) : A[X] := P.map (algebraMap ℚ A)

theorem ev_embed (P:ℚ[X]) (x:ℚ) :
    ev (A:=A) x (embed P)=algebraMap ℚ A (P.eval x) := by
  change (P.map (algebraMap ℚ A)).eval₂ (RingHom.id A) _=_
  rw [Polynomial.eval₂_map]
  simp

theorem ev_C (x:ℚ) (a:A) : ev (A:=A) x (C a)=a := by
  change (C a).eval₂ (RingHom.id A) _=_
  simp

theorem embed_coeff (P:ℚ[X]) (k:ℕ) : (embed (A:=A) P).coeff k=algebraMap ℚ A (P.coeff k) := by
  simp [embed]

/-- Apply a scalar-valued linear functional coefficient by coefficient. -/
def project (L:A→ₗ[ℚ]ℚ) (P:A[X]) : ℚ[X] :=
  P.sum (fun k a=>monomial k (L a))

theorem project_coeff (L:A→ₗ[ℚ]ℚ) (P:A[X]) (k:ℕ) :
    (project L P).coeff k=L (P.coeff k) := by
  classical
  rw [project,Polynomial.coeff_sum,Polynomial.sum_def]
  by_cases hk:k∈P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      simp [Polynomial.coeff_monomial,hne]
    · intro hn; exact (hn hk).elim
  · have hz:P.coeff k=0:=notMem_support_iff.mp hk
    rw [hz,map_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hne:j≠k:=fun h=>hk (h ▸ hj)
    simp [Polynomial.coeff_monomial,hne]

theorem project_eval (L:A→ₗ[ℚ]ℚ) (P:A[X]) (x:ℚ) :
    (project L P).eval x = L (ev x P) := by
  unfold project
  rw [Polynomial.sum_def]
  change (Polynomial.evalRingHom x) (∑ k∈P.support,monomial k (L (P.coeff k))) =
    L (P.eval₂ (RingHom.id A) (algebraMap ℚ A x))
  rw [map_sum,Polynomial.eval₂_eq_sum,Polynomial.sum_def,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change (monomial k (L (P.coeff k))).eval x = _
  rw [Polynomial.eval_monomial,RingHom.id_apply,←map_pow]
  have h : P.coeff k*algebraMap ℚ A (x^k) = (x^k) • P.coeff k := by
    rw [Algebra.smul_def]
    exact (Algebra.commutes (x^k) (P.coeff k)).symm
  rw [h,map_smul]
  simp [mul_comm]

theorem sumPoly_coeff_zero (P:ℚ[X]) : (FMPAlgebra.sumPoly P).coeff 0=0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa using FMPAlgebra.sumPoly_eval P 0

theorem coeff0_pow (P:A[X]) (k:ℕ) : (P^k).coeff 0=P.coeff 0 ^ k :=
  map_pow (Polynomial.constantCoeff : A[X]→+*A) P k

theorem coeff1_pow_ge2 (P:A[X]) (h:P.coeff 0=0) (k:ℕ) (hk:2≤k) : (P^k).coeff 1=0 := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+2 := ⟨k-2,by omega⟩
  rw [pow_add,Polynomial.mul_coeff_one,coeff0_pow]
  have h2:(P^2).coeff 1=0 := by rw [pow_two,Polynomial.mul_coeff_one,h]; simp
  rw [h2,coeff0_pow,h]
  simp

theorem inverse_factorial (k:ℕ) (a:A) :
    algebraMap ℚ A ((k.factorial:ℚ)⁻¹)*(k.factorial•a)=a := by
  rw [nsmul_eq_mul]
  have hc : (k.factorial:A)=algebraMap ℚ A (k.factorial:ℚ) := by simp
  rw [hc,←mul_assoc,←map_mul]
  have hn:(k.factorial:ℚ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  simp [hn]

def tailPoly (F P:A[X]) (q:ℕ) : A[X] :=
  C (algebraMap ℚ A (((q/2).factorial:ℚ)⁻¹)) *
    (if q%2=0 then P^(q/2) else F*P^(q/2))

theorem tailPoly_even (F P:A[X]) (k:ℕ) :
    tailPoly F P (2*k)=C (algebraMap ℚ A ((k.factorial:ℚ)⁻¹))*P^k := by
  unfold tailPoly
  have h1:(2*k)/2=k:=by omega
  have h2:(2*k)%2=0:=by omega
  rw [h1,h2,ite_eq_left rfl]

theorem tailPoly_odd (F P:A[X]) (k:ℕ) :
    tailPoly F P (2*k+1)=C (algebraMap ℚ A ((k.factorial:ℚ)⁻¹))*(F*P^k) := by
  unfold tailPoly
  have h1:(2*k+1)/2=k:=by omega
  have h2:(2*k+1)%2=1:=by omega
  rw [h1,h2,ite_eq_right (by decide : ¬(1:ℕ)=0)]

theorem tailPoly_ev (F P:A[X]) (q:ℕ) (x:ℚ) (vs:List A) (h:FMPExterior.Anti vs)
    (hF:ev x F=vs.sum) (hP:ev x P=FMPExterior.pairSum vs) :
    ev x (tailPoly F P q)=FMPExterior.orderedCoeff vs q := by
  let k:=q/2
  have he:=FMPExterior.factorial_coeff vs h k
  have hpar:q=2*k∨q=2*k+1:=by dsimp [k]; omega
  rcases hpar with hq|hq
  · rw [hq,tailPoly_even,map_mul,ev_C,map_pow,hP,←he.1]
    exact inverse_factorial _ _
  · rw [hq,tailPoly_odd,map_mul,ev_C,map_mul,map_pow,hF,hP,←he.2]
    exact inverse_factorial _ _

theorem tailPoly_zero (F P:A[X]) (q:ℕ) (hF:F.coeff 0=0) (hP:P.coeff 0=0) :
    (tailPoly F P q).coeff 0=if q=0 then 1 else 0 := by
  let k:=q/2
  have hpar:q=2*k∨q=2*k+1:=by dsimp [k]; omega
  rcases hpar with hq|hq
  · rw [hq,tailPoly_even,Polynomial.mul_coeff_zero,Polynomial.coeff_C_zero,coeff0_pow,hP]
    by_cases hk:k=0
    · rw [hk]
      norm_num
    · rw [zero_pow hk,mul_zero,ite_eq_right (by omega)]
  · rw [hq,tailPoly_odd,Polynomial.mul_coeff_zero,Polynomial.mul_coeff_zero,hF,zero_mul,mul_zero,ite_eq_right (by omega)]

theorem tailPoly_linear (F P:A[X]) (q:ℕ) (hF:F.coeff 0=0) (hP:P.coeff 0=0) :
    (tailPoly F P q).coeff 1=if q=1 then F.coeff 1 else if q=2 then P.coeff 1 else 0 := by
  by_cases h0:q=0
  · subst q
    have he:tailPoly F P 0=1:=by
      rw [show (0:ℕ)=2*0 by decide,tailPoly_even]
      norm_num
    rw [he]
    rw [Polynomial.coeff_one]; norm_num
  by_cases h1:q=1
  · subst q
    have he:tailPoly F P 1=F:=by
      rw [show (1:ℕ)=2*0+1 by decide,tailPoly_odd]
      norm_num
    rw [he,ite_eq_left rfl]
  by_cases h2:q=2
  · subst q
    have he:tailPoly F P 2=P:=by
      rw [show (2:ℕ)=2*1 by decide,tailPoly_even]
      norm_num
    rw [he,ite_eq_right (by decide : ¬(2:ℕ)=1),ite_eq_left rfl]
  have h3:3≤q:=by omega
  rw [ite_eq_right h1,ite_eq_right h2]
  let k:=q/2
  have hpar:q=2*k∨q=2*k+1:=by dsimp [k]; omega
  rcases hpar with hq|hq
  · have hk:2≤k:=by omega
    rw [hq,tailPoly_even,Polynomial.mul_coeff_one,coeff1_pow_ge2 P hP k hk,Polynomial.coeff_C_of_ne_zero (by decide : (1:ℕ)≠0),mul_zero,zero_mul,add_zero]
  · have hk:0<k:=by omega
    rw [hq,tailPoly_odd,Polynomial.mul_coeff_one,Polynomial.mul_coeff_one]
    rw [hF,coeff0_pow,hP,zero_pow (by omega : k≠0),zero_mul,mul_zero,add_zero]
    rw [Polynomial.coeff_C_of_ne_zero (by decide : (1:ℕ)≠0),mul_zero,zero_mul,add_zero]

#print axioms project_eval
#print axioms tailPoly_ev
#print axioms tailPoly_linear
end
end FMPPolyRing
