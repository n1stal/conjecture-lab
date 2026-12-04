module
public import PureTerminal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Abel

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

abbrev Hilbert (d:ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Gram (m:ℕ) := Fin m→Fin m→ℂ
def unitGram {m:ℕ}(Γ:Gram m):Prop := ∀i,Γ i i=1
def actualGram {m d:ℕ}(ψ:Fin m→Hilbert d):Gram m :=
  fun i j=>⟪ψ i,ψ j⟫_ℂ

def weightedGram {m:ℕ}(Γ:Gram m)(p:Prior m)(i j:Fin m):ℂ :=
  ((Real.sqrt (p i)*Real.sqrt (p j):ℝ):ℂ)*Γ i j

/-- Weighted physical outcome vectors of a finite quantum measurement.
Each outcome may have an arbitrary finite-dimensional residual vector.
The completeness equation is the exact preservation of the Gram of
the prior-scaled signal kets by the direct-sum measurement isometry.
A separate physical bridge identifies this with ordinary finite POVMs
on the span of the possible signals. There is no sign-probability or
projective-relaxation replacement here. -/
structure WeightedStep {m:ℕ}(Γ:Gram m)(p:Prior m) where
  outcomes:ℕ
  dimension:ℕ
  vec:Fin outcomes→Fin m→Hilbert dimension
  gram:∀ i j,(∑ y:Fin outcomes,⟪vec y i,vec y j⟫_ℂ)=weightedGram Γ p i j

variable {m:ℕ}{Γ:Gram m}{p:Prior m}

def posterior (M:WeightedStep Γ p)(y:Fin M.outcomes):Prior m :=
  fun i=>‖M.vec y i‖^2

lemma posterior_nonneg (M:WeightedStep Γ p)(y:Fin M.outcomes):PositivePrior (posterior M y) :=
  fun i=>sq_nonneg _

lemma sqrt_posterior (M:WeightedStep Γ p)(y:Fin M.outcomes)(i:Fin m):
    Real.sqrt (posterior M y i)=‖M.vec y i‖ :=
  Real.sqrt_sq (norm_nonneg _)

lemma posterior_label_mass (M:WeightedStep Γ p)(hp:PositivePrior p)(hg:unitGram Γ)(i:Fin m):
    (∑ y:Fin M.outcomes,posterior M y i)=p i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc
    _=∑ y:Fin M.outcomes,⟪M.vec y i,M.vec y i⟫_ℂ := by
      apply sum_congr rfl
      intro y hy
      unfold posterior
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
    _=weightedGram Γ p i i:=M.gram i i
    _=(p i:ℂ):=by rw [weightedGram,hg i,mul_one,Real.mul_self_sqrt (hp i)]

lemma posterior_mass (M:WeightedStep Γ p)(hp:PositivePrior p)(hg:unitGram Γ):
    (∑ y:Fin M.outcomes,mass (posterior M y))=mass p := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact posterior_label_mass M hp hg i

/-- Exact one-copy Bhattacharyya lower bound, for arbitrary grouped
outcomes/residual dimensions of an actual complete measurement. -/
theorem posterior_fidelity (M:WeightedStep Γ p)(i j:Fin m):
    Real.sqrt (p i)*Real.sqrt (p j)*‖Γ i j‖≤
      ∑ y:Fin M.outcomes,Real.sqrt (posterior M y i)*Real.sqrt (posterior M y j) := by
  calc
    _=‖weightedGram Γ p i j‖:=by
      unfold weightedGram
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _=‖∑ y:Fin M.outcomes,⟪M.vec y i,M.vec y j⟫_ℂ‖:=by rw [M.gram]
    _≤∑ y:Fin M.outcomes,‖⟪M.vec y i,M.vec y j⟫_ℂ‖:=norm_sum_le _ _
    _≤_:=by
      apply sum_le_sum
      intro y hy
      rw [sqrt_posterior,sqrt_posterior]
      exact norm_inner_le_norm _ _

def negativeGram (m:ℕ)(r:ℝ):Gram m :=
  fun i j=>if i=j then 1 else -(r:ℂ)

lemma negativeGram_unit (m:ℕ)(r:ℝ):unitGram (negativeGram m r) := by
  intro i;simp [negativeGram]
lemma negativeGram_norm {r:ℝ}(hr:0≤r){i j:Fin m}(h:i≠j):
    ‖negativeGram m r i j‖=r := by
  simp [negativeGram,h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

/-- Norm identity of the actual sum of the prior-scaled vectors for
the negative real Gram. This is where the sign/phase, rather than
only the modulus of each overlap, enters the stronger theorem. -/
theorem negative_sum_vectors {r:ℝ}(M:WeightedStep (negativeGram m r) p)(hp:PositivePrior p):
    (∑ y:Fin M.outcomes,‖∑ i:Fin m,M.vec y i‖^2)=mass p-2*r*B p := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc
    _=∑ y:Fin M.outcomes,⟪∑ i:Fin m,M.vec y i,∑ j:Fin m,M.vec y j⟫_ℂ := by
      apply sum_congr rfl
      intro y hy
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
    _=∑ y:Fin M.outcomes,∑ i:Fin m,∑ j:Fin m,⟪M.vec y i,M.vec y j⟫_ℂ := by
      simp_rw [sum_inner,inner_sum]
    _=∑ i:Fin m,∑ j:Fin m,∑ y:Fin M.outcomes,⟪M.vec y i,M.vec y j⟫_ℂ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _=∑ i:Fin m,∑ j:Fin m,weightedGram (negativeGram m r) p i j := by
      simp_rw [M.gram]
    _=((mass p-2*r*B p:ℝ):ℂ):=by
      have he (i j:Fin m):weightedGram (negativeGram m r) p i j=
          (if i=j then (p i:ℂ) else 0)-
            (r:ℂ)*(if i≠j then ((Real.sqrt (p i)*Real.sqrt (p j):ℝ):ℂ) else 0) := by
        by_cases h:i=j
        · subst j
          simp [weightedGram,negativeGram,Real.mul_self_sqrt (hp i)]
        · simp [weightedGram,negativeGram,h]
          ring
      simp_rw [he,sum_sub_distrib,←mul_sum]
      have hd (i:Fin m):(∑j:Fin m,if i=j then (p i:ℂ) else 0)=(p i:ℂ) := by simp
      simp_rw [hd]
      unfold mass B pairTotal
      push_cast
      have hh(i j:Fin m):((if i≠j then Real.sqrt (p i)*Real.sqrt (p j) else 0:ℝ):ℂ)=
          if i≠j then (Real.sqrt (p i):ℂ)*(Real.sqrt (p j):ℂ) else 0:=by
        by_cases h:i≠j <;> simp [h,Complex.ofReal_mul]
      simp_rw [hh]
      ring

variable [NeZero m]

lemma posterior_ell_bound (M:WeightedStep Γ p)(y:Fin M.outcomes):
    ell (posterior M y)≤‖∑ i:Fin m,M.vec y i‖ := by
  let w:=winner (posterior M y)
  let S:Finset (Fin m):=univ.erase w
  change max 0 (Real.sqrt (posterior M y w)-
      ∑i∈S,Real.sqrt (posterior M y i))≤_
  simp_rw [sqrt_posterior]
  apply max_le (norm_nonneg _)
  have he:(∑i:Fin m,M.vec y i)-∑i∈S,M.vec y i=M.vec y w := by
    rw [←sum_erase_add _ _ (mem_univ w)]
    change ((∑i∈S,M.vec y i)+M.vec y w)-(∑i∈S,M.vec y i)=_
    abel
  have hnorm:=norm_sub_le (∑i:Fin m,M.vec y i) (∑i∈S,M.vec y i)
  rw [he] at hnorm
  have htri:‖∑i∈S,M.vec y i‖≤∑i∈S,‖M.vec y i‖:=norm_sum_le _ _
  linarith

lemma negative_R_step {r:ℝ}(M:WeightedStep (negativeGram m r) p)(hp:PositivePrior p):
    2*r*B p≤∑y:Fin M.outcomes,R (posterior M y) := by
  have hh:(∑y:Fin M.outcomes,ell (posterior M y)^2)≤
      ∑y:Fin M.outcomes,‖∑i:Fin m,M.vec y i‖^2 :=
    sum_le_sum fun y _=>pow_le_pow_left₀ (ell_nonneg _) (posterior_ell_bound M y) 2
  rw [negative_sum_vectors M hp] at hh
  unfold R
  rw [sum_sub_distrib,posterior_mass M hp (negativeGram_unit _ _)]
  linarith

lemma weighted_square_Cauchy {ι:Type*}[Fintype ι](A Z:ι→ℝ)
    (hA:∀y,0≤A y)(hZ:∀y,A y=0→Z y=0):
    (∑y,Z y)^2≤(∑y,A y)*(∑y,(Z y)^2/A y) := by
  classical
  let x(y:ι):ℝ:=Real.sqrt (A y)
  let z(y:ι):ℝ:=Z y/x y
  have h1(y:ι):x y*z y=Z y := by
    by_cases h:A y=0
    · simp [x,z,h,hZ y h]
    · have hp:0<x y:=Real.sqrt_pos.mpr (lt_of_le_of_ne (hA y) (Ne.symm h))
      dsimp [z]
      field_simp <;> ring
  have h2(y:ι):(x y)^2=A y:=Real.sq_sqrt (hA y)
  have h3(y:ι):(z y)^2=(Z y)^2/A y:=by dsimp [z];rw [div_pow,h2]
  have H:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) x z
  simp_rw [h1,h2,h3] at H
  exact H

/-- The first step strengthens the universal r²-monotone negative
phase potential by the entire pairwise square-root sum. -/
theorem negative_T_sharp {r:ℝ}(hr:0≤r)(M:WeightedStep (negativeGram m r) p)
    (hp:PositivePrior p):
    r^2*(B p)^2/mass p≤∑y:Fin M.outcomes,T (posterior M y) := by
  by_cases hm:mass p=0
  · simp only [hm,div_zero]
    exact sum_nonneg fun y _=>T_nonneg (posterior_nonneg M y)
  · have hm0:0<mass p:=lt_of_le_of_ne (mass_nonneg hp) (Ne.symm hm)
    have hz(y:Fin M.outcomes)(hy:mass (posterior M y)=0):R (posterior M y)=0:=by
      have h1:=R_nonneg (posterior_nonneg M y)
      have h2:=R_le_mass (posterior M y)
      linarith
    have H:=weighted_square_Cauchy
      (fun y:Fin M.outcomes=>mass (posterior M y))
      (fun y=>R (posterior M y))
      (fun y=>mass_nonneg (posterior_nonneg M y)) hz
    rw [posterior_mass M hp (negativeGram_unit _ _)] at H
    have he(y:Fin M.outcomes):(R (posterior M y))^2/mass (posterior M y)=
        4*T (posterior M y) := by
      unfold T
      by_cases h:mass (posterior M y)=0
      · simp [h]
      · field_simp <;> ring
    simp_rw [he,←mul_sum] at H
    have hR:=negative_R_step M hp
    have hb:0≤2*r*B p:=by positivity [B_nonneg p]
    have hsq:=pow_le_pow_left₀ hb hR 2
    apply (div_le_iff₀ hm0).mpr
    nlinarith only [H,hsq]

theorem negative_T_step {r:ℝ}(hr:0≤r)(M:WeightedStep (negativeGram m r) p)
    (hp:PositivePrior p):
    r^2*T p≤∑y:Fin M.outcomes,T (posterior M y) := by
  apply le_trans _ (negative_T_sharp hr M hp)
  by_cases h:mass p=0
  · simp [T,h]
  · have hm:0<mass p:=lt_of_le_of_ne (mass_nonneg hp) (Ne.symm h)
    have hrp:R p≤2*B p:=(R_le_two_roots hp).trans
      (by have hh:=roots_le_B hp;nlinarith only [hh])
    have hs:=pow_le_pow_left₀ (R_nonneg hp) hrp 2
    have hmul:=mul_le_mul_of_nonneg_left hs (sq_nonneg r)
    have hh:(R p)^2/(4*mass p)≤(B p)^2/mass p := by
      apply (div_le_div_iff₀ (mul_pos (by norm_num) hm) hm).mpr
      have hh2:=mul_le_mul_of_nonneg_right hs hm.le
      nlinarith only [hh2]
    unfold T
    calc
      _≤r^2*((B p)^2/mass p):=mul_le_mul_of_nonneg_left hh (sq_nonneg r)
      _=_:=by ring

def uniformPrior (m:ℕ):Prior m:=fun _=>1/(m:ℝ)
lemma uniform_nonneg (m:ℕ):PositivePrior (uniformPrior m):=fun _=>by unfold uniformPrior;positivity

lemma uniform_mass (m:ℕ)[NeZero m]:mass (uniformPrior m)=1 := by
  have hm:(m:ℝ)≠0:=by exact_mod_cast NeZero.ne m
  simp [mass,uniformPrior,nsmul_eq_mul,hm]

lemma uniform_B (m:ℕ)[NeZero m]:B (uniformPrior m)=((m-1:ℕ):ℝ)/2 := by
  unfold B uniformPrior
  simp_rw [Real.mul_self_sqrt (show 0≤1/(m:ℝ) by positivity)]
  rw [pairTotal_const]
  have hm:(m:ℝ)≠0:=by exact_mod_cast NeZero.ne m
  field_simp <;> ring

def target (m:ℕ):ℝ:=((m-1:ℕ):ℝ)^2/4

theorem uniform_first_T {r:ℝ}(hr:0≤r)(M:WeightedStep (negativeGram m r) (uniformPrior m)):
    r^2*target m≤∑y:Fin M.outcomes,T (posterior M y) := by
  have h:=negative_T_sharp hr M (uniform_nonneg m)
  rw [uniform_mass,uniform_B,div_one] at h
  unfold target
  nlinarith only [h]

#print axioms posterior_fidelity
#print axioms negative_sum_vectors
#print axioms negative_T_step
#print axioms uniform_first_T
end PurePrefactor
end

