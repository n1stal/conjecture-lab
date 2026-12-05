module
public import PowerSumBase
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical

/-- Congruence of ordinary polynomial coefficients below a designated degree. -/
def LowEq (N : ℕ) (P Q : ℂ[X]) : Prop := ∀ j<N, P.coeff j=Q.coeff j

theorem LowEq.refl (N : ℕ) (P : ℂ[X]) : LowEq N P P := fun _ _=>rfl

theorem LowEq.symm {N : ℕ} {P Q : ℂ[X]} (h : LowEq N P Q) : LowEq N Q P :=
  fun j hj=>(h j hj).symm

theorem LowEq.trans {N : ℕ} {P Q R : ℂ[X]} (h : LowEq N P Q) (g : LowEq N Q R) :
    LowEq N P R := fun j hj=>(h j hj).trans (g j hj)

theorem LowEq.add {N : ℕ} {P Q R T : ℂ[X]}
    (h : LowEq N P Q) (g : LowEq N R T) : LowEq N (P+R) (Q+T) := by
  intro j hj
  simp only [coeff_add,h j hj,g j hj]

theorem LowEq.sub {N : ℕ} {P Q R T : ℂ[X]}
    (h : LowEq N P Q) (g : LowEq N R T) : LowEq N (P-R) (Q-T) := by
  intro j hj
  simp only [coeff_sub,h j hj,g j hj]

theorem LowEq.mono {N M : ℕ} {P Q : ℂ[X]} (h : LowEq N P Q) (hMN : M≤N) :
    LowEq M P Q := fun j hj=>h j (lt_of_lt_of_le hj hMN)

theorem LowEq.mul {N : ℕ} {P Q R T : ℂ[X]}
    (h : LowEq N P Q) (g : LowEq N R T) : LowEq N (P*R) (Q*T) := by
  intro j hj
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega),g ij.2 (by omega)]

theorem LowEq.derivative {N : ℕ} {P Q : ℂ[X]} (h : LowEq (N+1) P Q) :
    LowEq N P.derivative Q.derivative := by
  intro j hj
  rw [coeff_derivative,coeff_derivative,h (j+1) (by omega)]

theorem LowEq.shift {N k : ℕ} {P Q : ℂ[X]} (h : LowEq N P Q) :
    LowEq (N+k) (X^k*P) (X^k*Q) := by
  intro j hj
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases hkj:k≤j
  · simp only [hkj,if_true,h (j-k) (by omega)]
  · simp [hkj]

theorem lowEq_iff_dvd {N : ℕ} {P Q : ℂ[X]} : LowEq N P Q ↔ X^N∣P-Q := by
  rw [X_pow_dvd_iff]
  constructor <;> intro h j hj
  · rw [coeff_sub,h j hj,sub_self]
  · have he:=h j hj
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he

theorem lowEq_high_power {N k : ℕ} (h : N≤k) (P : ℂ[X]) : LowEq N (X^k*P) 0 := by
  intro j hj
  rw [coeff_X_pow_mul',coeff_zero]
  simp [show ¬k≤j by omega]

/-- Low-coefficient multiplication by a polynomial of constant coefficient 1
is injective, without any assumptions about its other coefficients. -/
theorem lowEq_cancel_right {N : ℕ} {A B P : ℂ[X]} (hP : P.coeff 0=1)
    (h : LowEq N (A*P) (B*P)) : LowEq N A B := by
  have hx : X∣P-1 := by
    apply X_dvd_iff.mpr
    simp [hP]
  obtain ⟨R,hR⟩:=hx
  have hc : IsCoprime (X:ℂ[X]) P := by
    refine ⟨-R,1,?_⟩
    have he : X*R=P-1 := hR.symm
    calc
      (-R)*X+1*P=-(X*R)+P := by ring
      _=1 := by rw [he]; ring
  apply lowEq_iff_dvd.mpr
  apply (IsCoprime.pow_left (m:=N) hc).dvd_of_dvd_mul_right
  have hd := lowEq_iff_dvd.mp h
  rwa [←sub_mul] at hd

/-- The first-n power-sum derivative coefficients have literal index j+1. -/
theorem sumDerivative_coeff_lt {n : ℕ} (z : Fin n→ℂ) {j : ℕ} (hj : j<n) :
    (sumDerivative z).coeff j=powerSum z (j+1) := by
  unfold sumDerivative
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp [Finset.mem_range.mpr hj]

end Erdos1983PowerSum
