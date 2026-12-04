module
public import PureMeasurement

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- Exact weighted second-moment deficit controls all deviations from
the binary posterior equality condition. -/
lemma second_moment_deficit {ι:Type*}[Fintype ι](A U:ι→ℝ)(a u r:ℝ)
    (hA:∀y,0≤A y)(ha:(∑y,A y)=a)(hF:r*a*u≤∑y,A y*U y)
    (hr:0≤r)(hu:0≤u):
    (∑y,A y*(U y-r*u)^2)≤(∑y,A y*(U y)^2)-r^2*a*u^2 := by
  have he:(∑y,A y*(U y-r*u)^2)=
      (∑y,A y*(U y)^2)-(2*r*u)*(∑y,A y*U y)+(r*u)^2*(∑y,A y) := by
    calc
      _=∑y,(A y*(U y)^2-(2*r*u)*(A y*U y)+(r*u)^2*A y):=by
        apply sum_congr rfl
        intro y hy
        ring
      _=_:=by rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum]
  rw [he,ha]
  have hh:=mul_le_mul_of_nonneg_left hF (show 0≤2*r*u by positivity)
  nlinarith only [hh]

variable {m:ℕ}{Γ:Gram m}{p:Prior m}

theorem pair_step_deficit (M:WeightedStep Γ p)(hp:PositivePrior p)(hg:unitGram Γ)
    {i j:Fin m}{r:ℝ}(hr:0≤r)(hov:‖Γ i j‖=r):
    (∑y:Fin M.outcomes,(posterior M y i+posterior M y j)*
      (pairU (posterior M y i) (posterior M y j)-r*pairU (p i) (p j))^2)≤
      (∑y:Fin M.outcomes,harm (posterior M y i) (posterior M y j))-r^2*harm (p i) (p j) := by
  let A(y:Fin M.outcomes):ℝ:=posterior M y i+posterior M y j
  let U(y:Fin M.outcomes):ℝ:=pairU (posterior M y i) (posterior M y j)
  let a:=p i+p j
  let u:=pairU (p i) (p j)
  have hA(y:Fin M.outcomes):0≤A y:=add_nonneg (posterior_nonneg M y i) (posterior_nonneg M y j)
  have hmass:(∑y,A y)=a:=by
    unfold A a
    rw [sum_add_distrib,posterior_label_mass M hp hg,posterior_label_mass M hp hg]
  have hF:r*a*u≤∑y,A y*U y := by
    have hh:=posterior_fidelity M i j
    rw [hov,sqrt_pair_eq_Au (hp i) (hp j)] at hh
    have hpost(y:Fin M.outcomes):=
      sqrt_pair_eq_Au (posterior_nonneg M y i) (posterior_nonneg M y j)
    simp_rw [hpost] at hh
    change r*a*u≤_
    unfold A U
    calc
      _=a*u*r:=by ring
      _≤_:=hh
  have H:=second_moment_deficit A U a u r hA hmass hF hr (u_nonneg (hp i) (hp j))
  have hpost(y:Fin M.outcomes):=
    harm_eq_Au2 (posterior_nonneg M y i) (posterior_nonneg M y j)
  simp_rw [hpost,harm_eq_Au2 (hp i) (hp j)]
  unfold A U a u at H
  convert H using 1 <;> ring

theorem pair_step (M:WeightedStep Γ p)(hp:PositivePrior p)(hg:unitGram Γ)
    {i j:Fin m}{r:ℝ}(hr:0≤r)(hov:‖Γ i j‖=r):
    r^2*harm (p i) (p j)≤∑y:Fin M.outcomes,harm (posterior M y i) (posterior M y j) := by
  have H:=pair_step_deficit M hp hg hr hov
  have h0:0≤∑y:Fin M.outcomes,(posterior M y i+posterior M y j)*
      (pairU (posterior M y i) (posterior M y j)-r*pairU (p i) (p j))^2 :=
    sum_nonneg fun y _=>mul_nonneg
      (add_nonneg (posterior_nonneg M y i) (posterior_nonneg M y j)) (sq_nonneg _)
  linarith only [H,h0]

/-- A fixed contraction strictly below r² on fourth moments, modulo
the exact pairwise harmonic deficit. -/
lemma fourth_scalar_constants {r:ℝ}(hr:0<r)(hr1:r<1):
    ∃ lam c:ℝ,0≤lam ∧ lam<r^2 ∧ 0≤c ∧
      ∀u v:ℝ,0≤u→u≤1/2→0≤v→v≤1/2→
        v^4≤lam*u^4+c*(v-r*u)^2 := by
  let a:ℝ:=(1-r)/4
  let lam:ℝ:=((1+a)*r)^4
  let c:ℝ:=(1+a⁻¹)^4
  have ha:0<a:=by dsimp [a];linarith
  have hA:0≤(1+a)*r:=by positivity
  have hB:0≤(1+a)^2*r:=by positivity
  have hlt:(1+a)^2*r<1:=by
    dsimp [a]
    have hd:0<1-r:=by linarith
    nlinarith only [hd,sq_nonneg (1-r),mul_nonneg hd.le (sq_nonneg (1-r))]
  have hlt2:((1+a)^2*r)^2<1:=by
    simpa using (sq_lt_sq₀ hB (by norm_num : (0:ℝ)≤1)).mpr hlt
  have hlam:lam<r^2:=by
    dsimp [lam]
    have hh:=mul_lt_mul_of_pos_right hlt2 (sq_pos_of_pos hr)
    nlinarith only [hh]
  refine ⟨lam,c,by dsimp [lam];positivity,hlam,by dsimp [c];positivity,?_⟩
  intro u v hu hu1 hv hv1
  let Δ:ℝ:=v-r*u
  have hru:0≤r*u:=mul_nonneg hr.le hu
  have hru1:r*u≤1/2:=by
    exact (mul_le_of_le_one_left hu hr1.le).trans hu1
  have hD:|Δ|≤1:=by
    apply abs_le.mpr
    dsimp [Δ]
    constructor <;> linarith
  by_cases hh:|Δ|≤a*r*u
  · have hle:v≤((1+a)*r)*u:=by
      have h:=le_abs_self Δ
      dsimp [Δ] at h hh
      nlinarith only [h,hh]
    have hpow:=pow_le_pow_left₀ hv hle 4
    have hz:0≤c*(v-r*u)^2:=by positivity
    dsimp [lam]
    rw [mul_pow] at hpow
    nlinarith only [hpow,hz]
  · have hsmall:r*u≤a⁻¹*|Δ|:=by
      have hlt':a*r*u < |Δ|:=lt_of_not_ge hh
      have hprod:r*u*a≤|Δ|:=by nlinarith only [hlt']
      have hdv: r*u≤|Δ|/a:=(le_div_iff₀ ha).mpr hprod
      calc
        r*u≤|Δ|/a:=hdv
        _=a⁻¹*|Δ|:=by ring
    have hle:v≤(1+a⁻¹)*|Δ|:=by
      have h:=le_abs_self Δ
      dsimp [Δ] at h
      nlinarith only [h,hsmall]
    have hpow:=pow_le_pow_left₀ hv hle 4
    have hDsq:|Δ|^2≤1:=by
      simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr hD
    have hD4:|Δ|^4≤Δ^2:=by
      have hh:=mul_le_mul_of_nonneg_right hDsq (sq_nonneg |Δ|)
      rw [sq_abs] at hh
      nlinarith only [hh,sq_abs Δ]
    have hc:0≤(1+a⁻¹)^4:=by positivity
    have hm:=mul_le_mul_of_nonneg_left hD4 hc
    rw [mul_pow] at hpow
    have hz:0≤lam*u^4:=by positivity [show 0≤lam by dsimp [lam];positivity]
    change v^4≤lam*u^4+c*Δ^2
    dsimp [c]
    nlinarith only [hpow,hm,hz]

/-- Global one-step harmonic/fourth estimates use the literal
offdiagonal Gram modulus r on all unequal labels. -/
theorem all_pairs_step (M:WeightedStep Γ p)(hp:PositivePrior p)(hg:unitGram Γ)
    {r:ℝ}(hr:0≤r)(hov:∀ i j:Fin m,i≠j→‖Γ i j‖=r):
    r^2*C p≤∑y:Fin M.outcomes,C (posterior M y) := by
  unfold C
  rw [←pairTotal_sum,←pairTotal_smul]
  apply pairTotal_mono
  intro i j hij
  exact pair_step M hp hg hr (hov i j hij)

theorem all_pairs_fourth_step (M:WeightedStep Γ p)(hp:PositivePrior p)(hg:unitGram Γ)
    {r lam c:ℝ}(hr:0≤r)(hc:0≤c)(hov:∀ i j:Fin m,i≠j→‖Γ i j‖=r)
    (hscalar:∀u v:ℝ,0≤u→u≤1/2→0≤v→v≤1/2→v^4≤lam*u^4+c*(v-r*u)^2):
    (∑y:Fin M.outcomes,G (posterior M y))≤lam*G p+c*((∑y:Fin M.outcomes,C (posterior M y))-r^2*C p) := by
  have hpairs(i j:Fin m)(hij:i≠j):
      (∑y:Fin M.outcomes,fourth (posterior M y i) (posterior M y j))≤
        lam*fourth (p i) (p j)+
          c*((∑y:Fin M.outcomes,harm (posterior M y i) (posterior M y j))-
            r^2*harm (p i) (p j)) := by
    let A(y:Fin M.outcomes):ℝ:=posterior M y i+posterior M y j
    let U(y:Fin M.outcomes):ℝ:=pairU (posterior M y i) (posterior M y j)
    let u:=pairU (p i) (p j)
    have hmass:(∑y,A y)=p i+p j:=by
      unfold A
      rw [sum_add_distrib,posterior_label_mass M hp hg,posterior_label_mass M hp hg]
    have hA(y:Fin M.outcomes):0≤A y:=add_nonneg (posterior_nonneg M y i) (posterior_nonneg M y j)
    have H1:(∑y,A y*(U y)^4)≤∑y,A y*(lam*u^4+c*(U y-r*u)^2):=
      sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left
        (hscalar u (U y) (u_nonneg (hp i) (hp j)) (u_le_half (hp i) (hp j))
          (u_nonneg (posterior_nonneg M y i) (posterior_nonneg M y j))
          (u_le_half (posterior_nonneg M y i) (posterior_nonneg M y j))) (hA y))
    have he:(∑y,A y*(lam*u^4+c*(U y-r*u)^2))=
        lam*((∑y,A y)*u^4)+c*(∑y,A y*(U y-r*u)^2):=by
      calc
        _=∑y,(lam*u^4*A y+c*(A y*(U y-r*u)^2)):=by
          apply sum_congr rfl
          intro y hy
          ring
        _=_:=by rw [sum_add_distrib,←mul_sum,←mul_sum];ring
    rw [he,hmass] at H1
    have H2:=mul_le_mul_of_nonneg_left (pair_step_deficit M hp hg hr (hov i j hij)) hc
    rw [fourth_eq_Au4 (hp i) (hp j)]
    have hpost(y:Fin M.outcomes):=
      fourth_eq_Au4 (posterior_nonneg M y i) (posterior_nonneg M y j)
    simp_rw [hpost]
    unfold A U u at H1
    nlinarith only [H1,H2]
  unfold C G
  rw [←pairTotal_sum,←pairTotal_sum,←pairTotal_smul,←pairTotal_smul,←pairTotal_sub,
    ←pairTotal_smul,←pairTotal_add]
  apply pairTotal_mono
  exact hpairs

#print axioms pair_step_deficit
#print axioms fourth_scalar_constants
#print axioms all_pairs_fourth_step
end PurePrefactor
end

