module
public import PurePhasePotential

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {m:ℕ}{Γ:Gram m}{p:Prior m}{r:ℝ}

def HermGram (Γ:Gram m):Prop := ∀i j,star (Γ j i)=Γ i j

lemma actualGram_herm {d:ℕ}(ψ:Fin m→Hilbert d):HermGram (actualGram ψ) :=
  fun i j=>inner_conj_symm (ψ i) (ψ j)

lemma actualGram_unit {d:ℕ}(ψ:Fin m→Hilbert d)(hn:∀i,‖ψ i‖=1):
    unitGram (actualGram ψ) := by
  intro i
  unfold actualGram
  rw [inner_self_eq_norm_sq_to_K,hn i]
  norm_num

/-- The unit phase which transforms the negative-real overlap -r to
the actual complex overlap. -/
def gramPhase (Γ:Gram m)(r:ℝ)(i j:Fin m):ℂ := -(Γ i j)/(r:ℂ)

lemma gramPhase_norm (hr:0<r){i j:Fin m}(hov:‖Γ i j‖=r):
    ‖gramPhase Γ r i j‖=1 := by
  unfold gramPhase
  rw [norm_div,norm_neg,hov,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact div_self hr.ne'

lemma gramPhase_star (hΓ:HermGram Γ)(i j:Fin m):
    star (gramPhase Γ r j i)=gramPhase Γ r i j := by
  unfold gramPhase
  rw [star_div₀,star_neg,hΓ i j]
  simp

lemma gramPhase_cancel (hr:0<r){i j:Fin m}(hij:i≠j):
    gramPhase Γ r i j*negativeGram m r i j=Γ i j := by
  have hrc:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  simp only [gramPhase,negativeGram,ite_eq_right hij]
  field_simp
  <;> ring

def twistCoefficient (Γ:Gram m)(r:ℝ)(a b k:Fin m):ℂ :=
  if k=b then gramPhase Γ r a b else 1

lemma twistCoefficient_norm (hr:0<r){a b:Fin m}(hab:a≠b)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)(k:Fin m):
    ‖twistCoefficient Γ r a b k‖=1 := by
  unfold twistCoefficient
  split_ifs
  · exact gramPhase_norm hr (hov a b hab)
  · simp

lemma vec_zero_of_posterior {M:WeightedStep Γ p}(y:Fin M.outcomes)(i:Fin m)
    (h:posterior M y i=0):M.vec y i=0 := by
  apply norm_eq_zero.mp
  have hh:‖M.vec y i‖^2=0:=h
  by_contra hn
  have hpos:0<‖M.vec y i‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  linarith [sq_pos_of_pos hpos]

section Transport

variable (M:WeightedStep (negativeGram m r) p)
variable (a b:Fin M.outcomes→Fin m)

def twistVector (y:Fin M.outcomes)(k:Fin m):Hilbert M.dimension :=
  twistCoefficient Γ r (a y) (b y) k • M.vec y k

lemma twistVector_norm (hab:∀y,a y≠b y)(hr:0<r)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)(y:Fin M.outcomes)(k:Fin m):
    ‖twistVector (Γ:=Γ) M a b y k‖=‖M.vec y k‖ := by
  rw [twistVector,norm_smul,twistCoefficient_norm hr (hab y) hov,one_mul]

lemma twistVector_zero (hS:∀y,TwoSupported (posterior M y) (a y) (b y))
    (y:Fin M.outcomes)(k:Fin m)
    (ha:k≠a y)(hb:k≠b y):
    twistVector (Γ:=Γ) M a b y k=0 := by
  unfold twistVector
  rw [vec_zero_of_posterior y k (hS y k ha hb),smul_zero]

lemma twistVector_offdiag (hab:∀y,a y≠b y)
    (hS:∀y,TwoSupported (posterior M y) (a y) (b y))(hh:HermGram Γ)
    (y:Fin M.outcomes)(i j:Fin m)(hij:i≠j):
    ⟪twistVector (Γ:=Γ) M a b y i,twistVector (Γ:=Γ) M a b y j⟫_ℂ=
      gramPhase Γ r i j*⟪M.vec y i,M.vec y j⟫_ℂ := by
  by_cases hi:i=a y
  · by_cases hj:j=b y
    · rw [hi,hj]
      unfold twistVector twistCoefficient
      rw [ite_eq_right (hab y),ite_eq_left rfl,one_smul,inner_smul_right]
    · have hj':j≠a y:=by intro he;exact hij (hi.trans he.symm)
      rw [twistVector_zero M a b hS y j hj' hj,
        vec_zero_of_posterior y j (hS y j hj' hj)]
      simp
  · by_cases hi':i=b y
    · by_cases hj:j=a y
      · rw [hi',hj]
        unfold twistVector twistCoefficient
        rw [ite_eq_left rfl,ite_eq_right (hab y),one_smul,inner_smul_left,starRingEnd_apply,gramPhase_star hh]
      · have hj':j≠b y:=by intro he;exact hij (hi'.trans he.symm)
        rw [twistVector_zero M a b hS y j hj hj',
          vec_zero_of_posterior y j (hS y j hj hj')]
        simp
    · rw [twistVector_zero M a b hS y i hi hi',
        vec_zero_of_posterior y i (hS y i hi hi')]
      simp

/-- Every two-supported outcome of the already verified negative-Gram
measurement can have its pair-specific phase rotated. The exact Gram
identity and all posterior weights are preserved, even at zero priors. -/
def twistStep (hab:∀y,a y≠b y)
    (hS:∀y,TwoSupported (posterior M y) (a y) (b y))(hr:0<r)
    (hΓ:unitGram Γ)(hh:HermGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r): WeightedStep Γ p where
  outcomes:=M.outcomes
  dimension:=M.dimension
  vec:=twistVector (Γ:=Γ) M a b
  gram i j:=by
    by_cases hij:i=j
    · subst j
      have h(y:Fin M.outcomes):
          ⟪twistVector (Γ:=Γ) M a b y i,twistVector (Γ:=Γ) M a b y i⟫_ℂ=
            ⟪M.vec y i,M.vec y i⟫_ℂ:=by
        rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
          twistVector_norm M a b hab hr hov]
      simp_rw [h]
      rw [M.gram,weightedGram,weightedGram,negativeGram_unit,hΓ i]
    · have hterm(y:Fin M.outcomes):
          ⟪twistVector (Γ:=Γ) M a b y i,twistVector (Γ:=Γ) M a b y j⟫_ℂ=
            gramPhase Γ r i j*⟪M.vec y i,M.vec y j⟫_ℂ:=
          twistVector_offdiag M a b hab hS hh y i j hij
      simp_rw [hterm,←mul_sum]
      rw [M.gram,weightedGram,weightedGram]
      calc
        _=((Real.sqrt (p i)*Real.sqrt (p j):ℝ):ℂ)*
            (gramPhase Γ r i j*negativeGram m r i j):=by ring
        _=_:=by rw [gramPhase_cancel hr hij]

lemma twistStep_posterior (hab:∀y,a y≠b y)
    (hS:∀y,TwoSupported (posterior M y) (a y) (b y))(hr:0<r)
    (hΓ:unitGram Γ)(hh:HermGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)(y:Fin M.outcomes):
    posterior (twistStep M a b hab hS hr hΓ hh hov) y=posterior M y := by
  funext i
  change ‖twistVector (Γ:=Γ) M a b y i‖^2=‖M.vec y i‖^2
  rw [twistVector_norm M a b hab hr hov]

end Transport

theorem phase_binary_step (hr:0<r)(hr1:r<1)(hp:PositivePrior p)
    (hΓ:unitGram Γ)(hh:HermGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    {i j:Fin m}(hij:i≠j)(hs:TwoSupported p i j):
    ∃ M:WeightedStep Γ p,
      (∀y:Fin M.outcomes,TwoSupported (posterior M y) i j) ∧
      (∑y:Fin M.outcomes,C (posterior M y))=r^2*C p ∧
      (∑y:Fin M.outcomes,G (posterior M y))=r^4*G p := by
  obtain ⟨M,hM,hMC,hMG⟩:=binary_step hr hr1 hp hij hs
  let Q:=twistStep (Γ:=Γ) M (fun _=>i) (fun _=>j)
    (fun _=>hij) hM hr hΓ hh hov
  have h(y:Fin M.outcomes):posterior Q y=posterior M y:=
    twistStep_posterior M (fun _=>i) (fun _=>j) (fun _=>hij) hM hr hΓ hh hov y
  refine ⟨Q,?_,?_,?_⟩
  · intro y
    rw [h y]
    exact hM y
  · change (∑y:Fin M.outcomes,C (posterior Q y))=_
    simp_rw [h]
    exact hMC
  · change (∑y:Fin M.outcomes,G (posterior Q y))=_
    simp_rw [h]
    exact hMG

theorem phase_binary_plan (N:ℕ)(hr:0<r)(hr1:r<1)(hp:PositivePrior p)
    (hΓ:unitGram Γ)(hh:HermGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    {i j:Fin m}(hij:i≠j)(hs:TwoSupported p i j):
    ∃ P:Plan Γ N p,total C P=r^(2*N)*C p ∧ total G P=r^(4*N)*G p := by
  induction N generalizing p with
  | zero=>exact ⟨.done p,by simp [total],by simp [total]⟩
  | succ N ih=>
    obtain ⟨M,hM,hMC,hMG⟩:=phase_binary_step hr hr1 hp hΓ hh hov hij hs
    choose Q hQ using fun y:Fin M.outcomes=>ih (posterior_nonneg M y) (hM y)
    refine ⟨.branch M Q,?_,?_⟩
    · simp only [total]
      simp_rw [(hQ _).1]
      rw [←mul_sum,hMC,show 2*(N+1)=2*N+2 by omega,pow_add]
      ring
    · simp only [total]
      simp_rw [(hQ _).2]
      rw [←mul_sum,hMG,show 4*(N+1)=4*N+4 by omega,pow_add]
      ring

variable [NeZero m]

theorem phase_uniform_pair_first (hm:2≤m)(hr:0<r)(hre:r≤1/((m-1:ℕ):ℝ))
    (hΓ:unitGram Γ)(hh:HermGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    ∃ M:WeightedStep Γ (uniformPrior m),
      (∀y:Fin M.outcomes,∃ i j:Fin m,i≠j ∧ TwoSupported (posterior M y) i j) ∧
      (∑y:Fin M.outcomes,C (posterior M y))=r^2*target m := by
  obtain ⟨M,hM,hMC⟩:=uniform_pair_first hm hr hre
  choose a b hab hS using hM
  let Q:=twistStep (Γ:=Γ) M a b hab hS hr hΓ hh hov
  have he(y:Fin M.outcomes):posterior Q y=posterior M y:=
    twistStep_posterior M a b hab hS hr hΓ hh hov y
  refine ⟨Q,?_,?_⟩
  · intro y
    rw [he y]
    exact ⟨a y,b y,hab y,hS y⟩
  · change (∑y:Fin M.outcomes,C (posterior Q y))=_
    simp_rw [he]
    exact hMC

theorem phase_uniform_plan_upper (hm:2≤m)(hr:0<r)(hr1:r<1)
    (hre:r≤1/((m-1:ℕ):ℝ))
    (hΓ:unitGram Γ)(hh:HermGram Γ)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    ∃ K:ℝ,0≤K ∧ ∀ N:ℕ,∃ P:Plan Γ (N+1) (uniformPrior m),
      total C P=r^(2*(N+1))*target m ∧ total G P=r^(4*N)*K := by
  obtain ⟨M,hM,hMC⟩:=phase_uniform_pair_first hm hr hre hΓ hh hov
  let K:ℝ:=∑y:Fin M.outcomes,G (posterior M y)
  have hK:0≤K:=sum_nonneg fun y _=>G_nonneg (posterior_nonneg M y)
  refine ⟨K,hK,?_⟩
  intro N
  have h(y:Fin M.outcomes):∃ P:Plan Γ N (posterior M y),
      total C P=r^(2*N)*C (posterior M y) ∧
      total G P=r^(4*N)*G (posterior M y) := by
    obtain ⟨i,j,hij,hs⟩:=hM y
    exact phase_binary_plan N hr hr1 (posterior_nonneg M y) hΓ hh hov hij hs
  choose Q hQ using h
  refine ⟨.branch M Q,?_,?_⟩
  · simp only [total]
    simp_rw [(hQ _).1]
    rw [←mul_sum,hMC,show 2*(N+1)=2*N+2 by omega,pow_add]
    ring
  · simp only [total]
    simp_rw [(hQ _).2]
    rw [←mul_sum]

#print axioms twistStep
#print axioms phase_binary_plan
#print axioms phase_uniform_plan_upper
end PurePrefactor
end

