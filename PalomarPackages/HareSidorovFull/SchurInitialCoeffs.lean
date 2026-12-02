module

public import SchurInitial
public import SchurPrefix

@[expose] public section

open Polynomial
namespace SchurPisot

private theorem cm0 (P Q : ℂ[X]) : (P*Q).coeff 0 = P.coeff 0*Q.coeff 0 := by
  simp

private theorem cm1 (P Q : ℂ[X]) :
    (P*Q).coeff 1 = P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0 := by
  rw [coeff_mul]
  rw [show (Finset.antidiagonal 1 : Finset (ℕ×ℕ)) = {(0,1),(1,0)} by decide]
  simp

private theorem cm2 (P Q : ℂ[X]) :
    (P*Q).coeff 2 = P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0 := by
  rw [coeff_mul]
  rw [show (Finset.antidiagonal 2 : Finset (ℕ×ℕ)) = {(0,2),(1,1),(2,0)} by decide]
  simp [add_assoc]

private theorem cm3 (P Q : ℂ[X]) :
    (P*Q).coeff 3 = P.coeff 0*Q.coeff 3+P.coeff 1*Q.coeff 2+P.coeff 2*Q.coeff 1+P.coeff 3*Q.coeff 0 := by
  rw [coeff_mul]
  rw [show (Finset.antidiagonal 3 : Finset (ℕ×ℕ)) = {(0,3),(1,2),(2,1),(3,0)} by decide]
  simp [add_assoc]

/-- Cancellation of the denominator M through degree three. The hypotheses
    specify the integral reciprocal trace prefix of N/M. -/
theorem initial_coeffs (A B N M : ℂ[X]) (a b : ℝ)
    (hM : M.coeff 0 ≠ 0)
    (hcross : (1-C (a:ℂ)*X)*A*M=(C (a:ℂ)-X)*N*B)
    (hn0 : N.coeff 0=M.coeff 0)
    (hn1 : N.coeff 1=M.coeff 1+5*M.coeff 0)
    (hn2 : N.coeff 2=M.coeff 2+5*M.coeff 1+13*M.coeff 0)
    (hn3 : N.coeff 3=M.coeff 3+5*M.coeff 2+13*M.coeff 1+(b:ℂ)*M.coeff 0) :
    A.coeff 0=(a:ℂ)*B.coeff 0 ∧
    A.coeff 1=(a:ℂ)*B.coeff 1+(g1 a:ℂ)*B.coeff 0 ∧
    A.coeff 2=(a:ℂ)*B.coeff 2+(g1 a:ℂ)*B.coeff 1+(g2 a:ℂ)*B.coeff 0 ∧
    A.coeff 3=(a:ℂ)*B.coeff 3+(g1 a:ℂ)*B.coeff 2+(g2 a:ℂ)*B.coeff 1+(g3 a b:ℂ)*B.coeff 0 := by
  have he : A*M-C (a:ℂ)*(X*(A*M))=C (a:ℂ)*(N*B)-X*(N*B) := by
    calc
      _ = (1-C (a:ℂ)*X)*A*M := by ring
      _ = (C (a:ℂ)-X)*N*B := hcross
      _ = _ := by ring
  have h0 := congrArg (fun P : ℂ[X] => P.coeff 0) he
  have h1 := congrArg (fun P : ℂ[X] => P.coeff 1) he
  have h2 := congrArg (fun P : ℂ[X] => P.coeff 2) he
  have h3 := congrArg (fun P : ℂ[X] => P.coeff 3) he
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul_zero,mul_zero,sub_zero,cm0,hn0] at h0
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul,cm0,cm1,hn0,hn1] at h1
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul,cm1,cm2,hn0,hn1,hn2] at h2
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul,cm2,cm3,hn0,hn1,hn2,hn3] at h3
  have ha0 : A.coeff 0=(a:ℂ)*B.coeff 0 := by
    apply (mul_right_cancel₀ hM)
    linear_combination h0
  have ha1 : A.coeff 1=(a:ℂ)*B.coeff 1+(g1 a:ℂ)*B.coeff 0 := by
    apply (mul_right_cancel₀ hM)
    rw [ha0] at h1
    unfold g1
    push_cast
    linear_combination h1
  have ha2 : A.coeff 2=(a:ℂ)*B.coeff 2+(g1 a:ℂ)*B.coeff 1+(g2 a:ℂ)*B.coeff 0 := by
    apply (mul_right_cancel₀ hM)
    rw [ha0,ha1] at h2
    unfold g1 at h2
    unfold g1 g2
    push_cast at h2 ⊢
    linear_combination h2
  have ha3 : A.coeff 3=(a:ℂ)*B.coeff 3+(g1 a:ℂ)*B.coeff 2+(g2 a:ℂ)*B.coeff 1+(g3 a b:ℂ)*B.coeff 0 := by
    apply (mul_right_cancel₀ hM)
    rw [ha0,ha1,ha2] at h3
    unfold g1 g2 at h3
    unfold g1 g2 g3
    push_cast at h3 ⊢
    linear_combination h3
  exact ⟨ha0,ha1,ha2,ha3⟩

/-- Combine the actual Pisot polynomial with its trace-derived reciprocal
    prefix to obtain a rational Schur function with all required coefficients. -/
theorem pisot_ratio_coeffs {q : ℝ} (h : OMA.S_arxiv_2010_01511.IsPisot q)
    (z : ℂ) (hz : Polynomial.aeval z (minpoly ℚ q)=0) (hzq : z ≠ (q:ℂ))
    (b : ℤ) :
    let P := (minpoly ℤ q).map (algebraMap ℤ ℂ)
    let N := C (P.coeff 0)*P
    let M := P.reverse
    ‖P.coeff 0‖=1 →
    N.coeff 0=M.coeff 0 →
    M.coeff 0=1 →
    N.coeff 1=M.coeff 1+5 →
    N.coeff 2=M.coeff 2+5*M.coeff 1+13 →
    N.coeff 3=M.coeff 3+5*M.coeff 2+13*M.coeff 1+(b:ℂ) →
    ∃ A B : ℂ[X],
      DiskSchur (fun w => A.eval w/B.eval w) ∧
      (∀ w : ℂ, ‖w‖<1 → B.eval w≠0) ∧
      (∀ n, star (A.coeff n)=A.coeff n) ∧
      (∀ n, star (B.coeff n)=B.coeff n) ∧
      A.coeff 0=((1/q:ℝ):ℂ)*B.coeff 0 ∧
      A.coeff 1=((1/q:ℝ):ℂ)*B.coeff 1+(g1 (1/q):ℂ)*B.coeff 0 ∧
      A.coeff 2=((1/q:ℝ):ℂ)*B.coeff 2+(g1 (1/q):ℂ)*B.coeff 1+(g2 (1/q):ℂ)*B.coeff 0 ∧
      A.coeff 3=((1/q:ℝ):ℂ)*B.coeff 3+(g1 (1/q):ℂ)*B.coeff 2+
        (g2 (1/q):ℂ)*B.coeff 1+(g3 (1/q) (b:ℝ):ℂ)*B.coeff 0 ∧
      A.eval z=0 := by
  let P := (minpoly ℤ q).map (algebraMap ℤ ℂ)
  let N := C (P.coeff 0)*P
  let M := P.reverse
  change ‖P.coeff 0‖=1 → N.coeff 0=M.coeff 0 → M.coeff 0=1 → _
  intro hunit hn0 hm0 hn1 hn2 hn3
  have hunit' : ‖((minpoly ℤ q).coeff 0:ℂ)‖=1 := by simpa [P,coeff_map] using hunit
  obtain ⟨A,B,hsch,hden,hAr,hBr,hcross,hzero⟩ := pisot_initial h hunit'
  have hm : M.coeff 0≠0 := by rw [hm0]; norm_num
  have hn1' : N.coeff 1=M.coeff 1+5*M.coeff 0 := by rwa [hm0,mul_one]
  have hn2' : N.coeff 2=M.coeff 2+5*M.coeff 1+13*M.coeff 0 := by rwa [hm0,mul_one]
  have hn3' : N.coeff 3=M.coeff 3+5*M.coeff 2+13*M.coeff 1+((b:ℝ):ℂ)*M.coeff 0 := by
    rw [hm0,mul_one]
    exact_mod_cast hn3
  obtain ⟨ha0,ha1,ha2,ha3⟩ := initial_coeffs A B N M (1/q) (b:ℝ)
    hm hcross hn0 hn1' hn2' hn3'
  exact ⟨A,B,hsch,hden,hAr,hBr,ha0,ha1,ha2,ha3,hzero z hzq hz⟩

end SchurPisot
#print axioms SchurPisot.pisot_ratio_coeffs
#print axioms SchurPisot.initial_coeffs
