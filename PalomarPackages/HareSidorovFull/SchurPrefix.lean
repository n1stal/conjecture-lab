module

public import SchurBridge

@[expose] public section
open Polynomial
namespace SchurPisot

noncomputable def stepA (A B : ℂ[X]) (p : ℂ) : ℂ[X] := (A - C p * B).divX
noncomputable def stepB (A B : ℂ[X]) (p : ℂ) : ℂ[X] := B - C p * A

theorem prefix_step0 {A B : ℂ[X]} {p c1 d0 : ℂ}
    (h0 : A.coeff 0 = p * B.coeff 0)
    (h1 : A.coeff 1 = p * B.coeff 1 + c1 * B.coeff 0)
    (r0 : (1-p^2)*d0=c1) :
    (stepA A B p).coeff 0 = d0 * (stepB A B p).coeff 0 := by
  simp [stepA,stepB,coeff_divX,coeff_C_mul,h0,h1]
  linear_combination - B.coeff 0 * r0

theorem prefix_step1 {A B : ℂ[X]} {p c1 c2 d0 d1 : ℂ}
    (h0 : A.coeff 0 = p * B.coeff 0)
    (h1 : A.coeff 1 = p * B.coeff 1 + c1 * B.coeff 0)
    (h2 : A.coeff 2 = p * B.coeff 2 + c1 * B.coeff 1 + c2 * B.coeff 0)
    (r0 : (1-p^2)*d0=c1) (r1 : (1-p^2)*d1=c2+p*c1*d0) :
    (stepA A B p).coeff 1 = d0 * (stepB A B p).coeff 1 + d1 * (stepB A B p).coeff 0 := by
  simp [stepA,stepB,coeff_divX,coeff_C_mul,h0,h1,h2]
  linear_combination -(B.coeff 1)*r0 -(B.coeff 0)*r1

theorem prefix_step2 {A B : ℂ[X]} {p c1 c2 c3 d0 d1 d2 : ℂ}
    (h0 : A.coeff 0 = p * B.coeff 0)
    (h1 : A.coeff 1 = p * B.coeff 1 + c1 * B.coeff 0)
    (h2 : A.coeff 2 = p * B.coeff 2 + c1 * B.coeff 1 + c2 * B.coeff 0)
    (h3 : A.coeff 3 = p * B.coeff 3 + c1 * B.coeff 2 + c2 * B.coeff 1 + c3 * B.coeff 0)
    (r0 : (1-p^2)*d0=c1) (r1 : (1-p^2)*d1=c2+p*c1*d0)
    (r2 : (1-p^2)*d2=c3+p*c1*d1+p*c2*d0) :
    (stepA A B p).coeff 2 = d0 * (stepB A B p).coeff 2 +
      d1 * (stepB A B p).coeff 1 + d2 * (stepB A B p).coeff 0 := by
  simp [stepA,stepB,coeff_divX,coeff_C_mul,h0,h1,h2,h3]
  linear_combination -(B.coeff 2)*r0 -(B.coeff 1)*r1 -(B.coeff 0)*r2


noncomputable def g1 (a : ℝ) := a^2+5*a-1
noncomputable def g2 (a : ℝ) := a^3+5*a^2+12*a-5
noncomputable def g3 (a b : ℝ) := a^4+5*a^3+12*a^2+a*b-5*a-13

noncomputable def d0 (a : ℝ) := (a^2+5*a-1)/(1-a^2)
noncomputable def d1 (a : ℝ) := (5*a^4+12*a^3+13*a-5)/(1-a^2)^2
noncomputable def d2 (a b : ℝ) := (12*a^6+a^5*b+38*a^4-2*a^3*b+120*a^3-37*a^2+a*b+5*a-13)/(1-a^2)^3
noncomputable def e0 (a : ℝ) := -(5*a^4+12*a^3+13*a-5)/(5*a*(2*a^2+5*a-2))
noncomputable def Jpoly (a b : ℝ) := 25*a^6+125*a^5-10*a^4*b+469*a^4-25*a^3*b+720*a^3+10*a^2*b-469*a^2+125*a-25
noncomputable def e1 (a b : ℝ) := (1-a^2)*Jpoly a b/(25*a^2*(2*a^2+5*a-2)^2)
noncomputable def f0 (a b : ℝ) := Jpoly a b/((5*a^3+7*a^2-18*a+5)*(5*a^3+17*a^2+8*a-5))

theorem g_to_d_recurrence (a b : ℝ) (ha : 1-a^2 ≠ 0) :
    (1-a^2)*d0 a=g1 a ∧
    (1-a^2)*d1 a=g2 a+a*g1 a*d0 a ∧
    (1-a^2)*d2 a b=g3 a b+a*g1 a*d1 a+a*g2 a*d0 a := by
  unfold d0 d1 d2 g1 g2 g3
  refine ⟨?_,?_,?_⟩ <;> field_simp [ha] <;> ring

theorem d_to_e_recurrence (a b : ℝ) (ha : 1-a^2 ≠ 0) (ha' : a ≠ 0)
    (h : a*(a*2+5)-2 ≠ 0) :
    (1-(d0 a)^2)*e0 a=d1 a ∧
    (1-(d0 a)^2)*e1 a b=d2 a b+d0 a*d1 a*e0 a := by
  unfold d0 d1 d2 e0 e1 Jpoly
  refine ⟨?_,?_⟩ <;> field_simp [ha,ha',h] <;> ring

theorem e_to_f_recurrence (a b : ℝ) (ha : a ≠ 0) (h : a*(a*2+5)-2 ≠ 0)
    (h1 : a*(a*(a*5+7)-18)+5 ≠ 0) (h2 : a*(a*(a*5+17)+8)-5 ≠ 0) :
    (1-(e0 a)^2)*f0 a b=e1 a b := by
  have hfac : 1-(e0 a)^2 = (1-a^2)*((5*a^3+7*a^2-18*a+5)*(5*a^3+17*a^2+8*a-5))/(25*a^2*(2*a^2+5*a-2)^2) := by
    unfold e0
    field_simp [ha,h]
    ring
  rw [hfac]
  unfold f0 e1
  have hp : (5*a^3+7*a^2-18*a+5)*(5*a^3+17*a^2+8*a-5) ≠ 0 := by
    apply mul_ne_zero
    · convert h1 using 1 ; ring
    · convert h2 using 1 ; ring
  generalize he : (5*a^3+7*a^2-18*a+5)*(5*a^3+17*a^2+8*a-5) = v at *
  field_simp [hp,ha,h]

theorem coeff_real_eval {A : ℂ[X]}
    (hre : ∀ n, star (A.coeff n) = A.coeff n) (x : ℝ) :
    star (A.eval (x:ℂ)) = A.eval (x:ℂ) := by
  have h : A.map (starRingEnd ℂ) = A := by ext n; simpa using hre n
  have E := Polynomial.eval_map_apply (starRingEnd ℂ) (p:=A) (x:ℂ)
  rw [h] at E
  simpa using E.symm

theorem coeff_real_stepA {A B : ℂ[X]} (p : ℝ)
    (hA : ∀ n, star (A.coeff n)=A.coeff n)
    (hB : ∀ n, star (B.coeff n)=B.coeff n) :
    ∀ n, star ((stepA A B (p:ℂ)).coeff n)=(stepA A B (p:ℂ)).coeff n := by
  intro n
  simp [stepA, coeff_divX, coeff_C_mul, hA,hB]

theorem coeff_real_stepB {A B : ℂ[X]} (p : ℝ)
    (hA : ∀ n, star (A.coeff n)=A.coeff n)
    (hB : ∀ n, star (B.coeff n)=B.coeff n) :
    ∀ n, star ((stepB A B (p:ℂ)).coeff n)=(stepB A B (p:ℂ)).coeff n := by
  intro n
  simp [stepB, coeff_C_mul, hA,hB]

end SchurPisot
