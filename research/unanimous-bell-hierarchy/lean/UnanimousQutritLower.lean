module
public import UnanimousBellAction
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

def rparam (n:ℕ):ℝ := 1/((n:ℝ)+1)
def qprob (n:ℕ)(a:Fin 3):ℝ := 
  if a=2 then rparam n else (1-rparam n)/2
def qphi (n:ℕ):LVec 3 := fun a => Real.sqrt (qprob n a)

lemma rparam_bounds {n:ℕ}(hn:0 < n):0 < rparam n∧rparam n < 1 := by
  unfold rparam
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    have h:(0:ℝ) < n := by exact_mod_cast hn
    linarith

lemma qprob_nonneg {n:ℕ}(hn:0 < n)(a:Fin 3):0 ≤ qprob n a := by
  unfold qprob
  have h := rparam_bounds hn
  split_ifs <;> linarith

lemma qphi_sq {n:ℕ}(hn:0 < n)(a:Fin 3):(qphi n a)^2=qprob n a := 
  Real.sq_sqrt (qprob_nonneg hn a)

lemma qphi_unit {n:ℕ}(hn:0 < n):ldot (qphi n) (qphi n)=1 := by
  unfold ldot
  simp_rw [←pow_two,qphi_sq hn,Fin.sum_univ_three]
  unfold qprob
  simp

lemma qnorm_closed {n:ℕ}(hn:0 < n)(ho:n%2=1):
    ‖fluctuation (n := n) (qphi n) (qphi_unit hn)‖^2=
      2*(1-(rparam n)^2)^n-2*(1-rparam n)^(2*n)+
       ((2:ℝ)^n-4)*(2*rparam n*(1-rparam n))^n := by
  rw [fluctuation_norm_sq ho]
  simp_rw [qphi_sq hn,Fin.sum_univ_three]
  unfold qprob
  simp only [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,ite_true,ite_false]
  let r := rparam n
  let a:ℝ := (1-r)/2
  have hd:4*a^2*(1-a^2)=4*a^2*(1-a^2) := rfl
  have h1:4*a*(1-a)=1-r^2 := by unfold a;ring
  have h2:4*a*a=(1-r)^2 := by unfold a;ring
  have h3:4*a*r=2*r*(1-r) := by unfold a;ring
  have h4:4*r*a=2*r*(1-r) := by unfold a;ring
  have h5:4*r*(1-r)=2*(2*r*(1-r)) := by ring
  change (4*a*(1-a))^n-(4*a*a)^n-(4*a*r)^n+
    (-(4*a*a)^n+(4*a*(1-a))^n-(4*a*r)^n)+
    (-(4*r*a)^n-(4*r*a)^n+(4*r*(1-r))^n)=
      2*(1-r^2)^n-2*(1-r)^(2*n)+((2:ℝ)^n-4)*(2*r*(1-r))^n
  rw [h1,h2,h3,h4,h5,show (2*(2*r*(1-r)))^n=(2:ℝ)^n*(2*r*(1-r))^n by rw [mul_pow],←pow_mul]
  ring

/-- All-N elementary strict arithmetic. With r=1/(N+1),
Bernoulli proves the first term >3/4, and applying Bernoulli to
the reciprocal gives the second term <=1/4. -/
lemma qnorm_gt_one {n:ℕ}(hn:3 ≤ n)(ho:n%2=1):
    1 < ‖fluctuation (n := n) (qphi n) (qphi_unit (by omega))‖^2 := by
  rw [qnorm_closed (by omega) ho]
  let r := rparam n
  have hr := rparam_bounds (n := n) (by omega)
  have hnR:(3:ℝ) ≤ n := by exact_mod_cast hn
  have hp:0 < (n:ℝ)+1 := by linarith
  have hnr:(n:ℝ)*r^2 < 1/4 := by
    unfold r rparam
    -- Prove directly by clearing the positive denominator.
    have hh:4*(n:ℝ) < ((n:ℝ)+1)^2 := by nlinarith [sq_pos_of_ne_zero (show (n:ℝ)-1≠0 by linarith)]
    rw [div_pow,one_pow]
    have he:(n:ℝ)/((n:ℝ)+1)^2 < 1/4 := 
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    simpa [div_eq_mul_inv] using he
  have hbern:1-(n:ℝ)*r^2 ≤ (1-r^2)^n := by
    have hh := one_add_mul_le_pow (a :=  -r^2) (by nlinarith [hr.1,hr.2]) n
    simpa [sub_eq_add_neg] using hh
  have hfirst:3/4 < (1-r^2)^n := by linarith
  have hN0:0 < (n:ℝ) := by linarith
  have hinv:(1-r)*(1+1/(n:ℝ))=1 := by
    unfold r rparam
    field_simp
    ring
  have hrecip:(2:ℝ) ≤ (1+1/(n:ℝ))^n := by
    have hh := one_add_mul_le_pow (a := 1/(n:ℝ)) (by linarith [show 0 ≤ 1/(n:ℝ) by positivity]) n
    have he:1+(n:ℝ)*(1/(n:ℝ))=2 := by field_simp;norm_num
    rw [he] at hh
    exact hh
  have hpow:((1-r)^n)*((1+1/(n:ℝ))^n)=1 := by
    rw [←mul_pow,hinv,one_pow]
  have hnon:0 ≤ (1-r)^n := pow_nonneg (by linarith [hr.2]) _
  have hhalf:(1-r)^n ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left hrecip hnon]
  have hsecond:(1-r)^(2*n) ≤ 1/4 := by
    rw [Nat.mul_comm,pow_mul]
    have hh := (sq_le_sq₀ hnon (by norm_num : 0 ≤ (1:ℝ)/2)).mpr hhalf
    norm_num at hh
    exact hh
  have h2:(4:ℝ) ≤ 2^n := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ n by omega)
    norm_num at hh
    exact hh
  have hthird:0 ≤ ((2:ℝ)^n-4)*(2*r*(1-r))^n := 
    mul_nonneg (sub_nonneg.mpr h2) (pow_nonneg (by nlinarith [hr.1,hr.2]) _)
  change 1 < 2*(1-r^2)^n-2*(1-r)^(2*n)+((2:ℝ)^n-4)*(2*r*(1-r))^n
  linarith

/-- The actual normalized qutrit superposition of the all-phi
sector and its Bell fluctuation. No postselection. -/
theorem qutrit_physical_violation {n:ℕ}(hn:3 ≤ n)(ho:n%2=1):
    ∃ ψ:Space n 3,∃ hψ:‖ψ‖=1,
      score ((reflectionMatrices n (qphi n) (qphi_unit (by omega))).model ψ hψ).behavior>1 := by
  let φ := qphi n
  have hφ:ldot φ φ=1 := qphi_unit (by omega)
  let P := phiKet (n := n) φ
  let V := fluctuation (n := n) φ hφ
  let B := reflectionBell (n := n) φ hφ
  let t := ‖V‖
  have ht:1 < t := by
    have h := qnorm_gt_one hn ho
    change 1 < t^2 at h
    nlinarith [norm_nonneg V]
  have ht0:0 < t := by linarith
  have hP:‖P‖=1 := phi_tensor_unit φ hφ
  have hPV:⟪P,V⟫_ℝ=0 := phi_fluctuation_orth (by omega) φ hφ
  have hVV:⟪V,B V⟫_ℝ=0 := fluctuation_self_orth (by omega) φ hφ
  have hB:B P=V := rfl
  have hcross:⟪P,B V⟫_ℝ=t^2 := by
    rw [←reflectionBell_sym φ hφ P V,hB,real_inner_self_eq_norm_sq]
  let W:Space n 3 := P+t⁻¹•V
  let c:ℝ := (Real.sqrt 2)⁻¹
  let ψ:Space n 3 := c•W
  have hc0:0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hc2:c^2=1/2 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hVP:⟪V,P⟫_ℝ=0 := by rw [real_inner_comm,hPV]
  have hnorm:‖W‖^2=2 := by
    rw [←real_inner_self_eq_norm_sq]
    unfold W
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hPV,hVP,real_inner_self_eq_norm_sq,hP,one_pow,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    change 1+t⁻¹*0+(t⁻¹*0+(t⁻¹)^2*t^2)=2
    field_simp
    ring
  have hψ:‖ψ‖=1 := by
    have hsq:‖ψ‖^2=1 := by
      unfold ψ
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hc2,hnorm]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hW:⟪W,B W⟫_ℝ=2*t := by
    unfold W
    simp only [map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hB,hPV,hcross,hVV,real_inner_self_eq_norm_sq]
    change 0+t⁻¹*t^2+(t⁻¹*t^2+t⁻¹*(t⁻¹*0))=2*t
    field_simp
    ring
  have hval:⟪ψ,B ψ⟫_ℝ=t := by
    unfold ψ
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,hW]
    nlinarith [hc2]
  refine ⟨ψ,hψ,?_⟩
  rw [Bell_score]
  change 1 < ⟪ψ,B ψ⟫_ℝ
  rw [hval]
  exact ht

#print axioms qnorm_gt_one
#print axioms qutrit_physical_violation
end UnanimousNS
