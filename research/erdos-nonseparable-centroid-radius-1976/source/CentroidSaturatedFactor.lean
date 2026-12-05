module
public import CentroidBase
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

/-- Saturated critical values determine the monic factorization of the squared
polynomial minus one, including the two distinct outer endpoints. -/
theorem saturated_factor {n : ℕ} (hn : 2≤n) (q : ℝ[X])
    (hm : q.Monic) (hd : q.natDegree=n) (hcenter : q.coeff (n-1)=0)
    (a b : ℝ) (hab:a<b) (hA:q.eval a=(-1:ℝ)^n) (hB:q.eval b=1)
    (c : Fin (n-1)→ℝ) (hc : StrictMono c)
    (hcInside : ∀i,a<c i ∧ c i<b)
    (hderiv : ∀i,q.derivative.eval (c i)=0) (hsat : ∀i, |q.eval (c i)| = 1) :
    a=-b ∧ (X^2-C (b^2))*q.derivative^2 = C ((n:ℝ)^2)*(q^2-1) := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  let v : ℝ[X] := C ((n:ℝ)⁻¹)*q.derivative
  have hvM : v.Monic := by
    unfold v Polynomial.Monic
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_derivative, hm.leadingCoeff, hd,
      one_mul, inv_mul_cancel₀ hnR]
  have hvD : v.natDegree=n-1 := by
    dsimp [v]
    rw [natDegree_C_mul (inv_ne_zero hnR), natDegree_derivative, hd]
  have hvRoot (i : Fin (n-1)) : v.IsRoot (c i) := by
    change v.eval (c i) = 0
    simp [v,hderiv i]
  let L : Fin (n-1) → ℝ[X] := fun i => X-C (c i)
  let P : ℝ[X] := ∏ i, L i
  have hLM (i : Fin (n-1)) : (L i).Monic := monic_X_sub_C _
  have hLc : Pairwise (fun i j => IsCoprime (L i) (L j)) :=
    pairwise_coprime_X_sub_C hc.injective
  have hPM : P.Monic := monic_prod_of_monic _ _ (fun i _=>hLM i)
  have hPD : P.natDegree=n-1 := by
    change (∏ i, L i).natDegree=n-1
    rw [natDegree_prod_of_monic (h:=fun i _=>hLM i)]
    simp [L]
  have hPv : P∣v :=
    Fintype.prod_dvd_of_coprime hLc fun i => dvd_iff_isRoot.mpr (hvRoot i)
  have hvP : v=P := eq_of_monic_of_dvd_of_natDegree_le hPM hvM hPv (by rw [hvD,hPD])
  let Q : ℝ[X] := q^2-1
  have hq2D : (q^2).natDegree=2*n := by rw [hm.natDegree_pow,hd]
  have hsmall : (1:ℝ[X]).natDegree<(q^2).natDegree := by rw [hq2D,natDegree_one]; omega
  have hQM : Q.Monic := (hm.pow 2).sub_of_left (degree_lt_degree hsmall)
  have hQD : Q.natDegree=2*n := by
    dsimp [Q]
    rw [natDegree_sub_eq_left_of_natDegree_lt hsmall,hq2D]
  have hQa : Q.IsRoot a := by
    change Q.eval a=0
    dsimp [Q]
    rw [eval_sub,eval_pow,eval_one,hA,←pow_mul,mul_comm n 2,pow_mul]
    norm_num
  have hQb : Q.IsRoot b := by
    change Q.eval b=0
    simp [Q,hB]
  have hQci (i : Fin (n-1)) : Q.IsRoot (c i) := by
    change Q.eval (c i)=0
    have he := congrArg (fun z:ℝ=>z^2) (hsat i)
    simp only [sq_abs,one_pow] at he
    simp [Q, he]
  have hQdci (i : Fin (n-1)) : Q.derivative.IsRoot (c i) := by
    change Q.derivative.eval (c i)=0
    simp [Q,pow_two,derivative_mul,hderiv i]
  have hQcritical : P^2 ∣ Q := by
    have h := Fintype.prod_dvd_of_coprime
      (s:=fun i:Fin (n-1)=>(L i)^2) (z:=Q)
      (fun i j hij => (hLc hij).pow)
      (fun i => (pow_dvd_pow (L i)
        (show 2≤Q.rootMultiplicity (c i) from
          (one_lt_rootMultiplicity_iff_isRoot hQM.ne_zero).mpr ⟨hQci i,hQdci i⟩)).trans
        (pow_rootMultiplicity_dvd Q (c i)))
    simpa only [Finset.prod_pow,P] using h
  let A : ℝ[X] := X-C a
  let B : ℝ[X] := X-C b
  have hAB : IsCoprime A B :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab.ne).isUnit
  have hAP : IsCoprime A P := IsCoprime.prod_right fun i _ =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hcInside i).1.ne).isUnit
  have hBP : IsCoprime B P := IsCoprime.prod_right fun i _ =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hcInside i).2.ne.symm).isUnit
  have hprod : A*B*P^2 ∣ Q := (hAP.pow_right.mul_left hBP.pow_right).mul_dvd
    (hAB.mul_dvd (dvd_iff_isRoot.mpr hQa) (dvd_iff_isRoot.mpr hQb)) hQcritical
  have hAM : A.Monic := monic_X_sub_C _
  have hBM : B.Monic := monic_X_sub_C _
  have hprodM : (A*B*P^2).Monic := (hAM.mul hBM).mul (hPM.pow 2)
  have hprodD : (A*B*P^2).natDegree=2*n := by
    rw [(hAM.mul hBM).natDegree_mul (hPM.pow 2),hAM.natDegree_mul hBM,
      hPM.natDegree_pow,hPD]
    simp [A,B] <;> omega
  have hfac : Q=A*B*v^2 := by
    rw [hvP]
    exact eq_of_monic_of_dvd_of_natDegree_le hprodM hQM hprod (by rw [hQD,hprodD])
  have hqnc : q.nextCoeff=0 := by
    simp [Polynomial.nextCoeff,hd,show n≠0 by omega,hcenter]
  have hvnc : v.nextCoeff=0 := by
    dsimp [v]
    rw [nextCoeff_C_mul]
    have h : q.derivative.nextCoeff=0 := by
      unfold Polynomial.nextCoeff
      rw [natDegree_derivative,hd,if_neg (show n-1≠0 by omega),
        coeff_derivative,show n-1-1+1=n-1 by omega,hcenter,zero_mul]
    rw [h,mul_zero]
  have hQnc : Q.nextCoeff=0 := by
    have hx : (q^2).nextCoeff=0 := by rw [hm.nextCoeff_pow,hqnc,nsmul_zero]
    unfold Polynomial.nextCoeff at hx ⊢
    rw [hQD,if_neg (show 2*n≠0 by omega)]
    change (q^2-1).coeff (2*n-1)=0
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (show (1:ℝ[X]).natDegree<2*n-1 by
        rw [natDegree_one]; omega),sub_zero]
    rwa [hq2D,if_neg (show 2*n≠0 by omega)] at hx
  have hcNC := congrArg Polynomial.nextCoeff hfac
  rw [hQnc,(hAM.mul hBM).nextCoeff_mul (hvM.pow 2),hAM.nextCoeff_mul hBM,
    hvM.nextCoeff_pow,hvnc,nsmul_zero,add_zero] at hcNC
  have haNC : A.nextCoeff = -a := nextCoeff_X_sub_C _
  have hbNC : B.nextCoeff = -b := nextCoeff_X_sub_C _
  rw [haNC,hbNC] at hcNC
  have ha : a=-b := by linarith
  have habEq : A*B=X^2-C (b^2) := by
    dsimp [A,B]
    rw [ha,map_neg,map_pow]
    ring
  have hvScale : C (n:ℝ)*v=q.derivative := by
    dsimp [v]
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hnR,map_one,one_mul]
  refine ⟨ha,?_⟩
  change (X^2-C (b^2))*q.derivative^2 = C ((n:ℝ)^2)*Q
  rw [hfac,habEq]
  calc
    (X^2-C (b^2))*q.derivative^2
        = (X^2-C (b^2))*(C (n:ℝ)*v)^2 := by rw [hvScale]
    _ = C ((n:ℝ)^2)*((X^2-C (b^2))*v^2) := by simp only [map_pow];ring

end Erdos1976Centroid
