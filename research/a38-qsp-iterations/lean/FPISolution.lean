module
public import FPICert34
public import FPIPhysicalCompact
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
open scoped Matrix Topology
open Filter Set Polynomial
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

theorem winding_event : 2*Real.pi≤(orbit alphaStar 554) 1 := by
  have hI:(10:ℝ)*((intOrbit 554).u:ℝ)>64*(Q:ℝ):=by
    exact_mod_cast winding_integer
  have hval:(64:ℝ)/10<val (intOrbit 554).u:=by
    unfold val
    apply (lt_div_iff₀ Qr_pos).mpr
    linarith
  have herr:=intOrbit_error safe_prefix554 554 (by decide)
  have hsmall:=orbitBudget_small 554 (by decide)
  have hc:|val (intOrbit 554).u-(orbit alphaStar 554) 1|<1/100:=
    (coord_diff_abs (valState (intOrbit 554)) (orbit alphaStar 554) 1).trans_lt
      (herr.trans_lt hsmall)
  have hupper:= (abs_lt.mp hc).2
  have hp:=Real.pi_lt_d2
  linarith

theorem bad_end : ¬Basin alphaStar 0 :=
  noncanonical_barrier alphaStar star_lt_pi b_star_pos 554 winding_event

/-- The finite reversed degree-six polynomial has all its zeros strictly
inside the unit disk, by the explicit Schur calculation. This is the
maximal (inside-root) convention of the original QSP inverse problem. -/
theorem R6_outside_nonzero (x:ℝ) (hx0:0≤x) (hx:x<1/3) (z:ℂ)
    (hz:1≤‖z‖) : R6 x z≠0 := by
  have hz0:z≠0:=by
    intro he;rw [he,norm_zero] at hz;norm_num at hz
  have hi:‖z⁻¹‖≤1:=by
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith [norm_nonneg z])).mpr hz
  have hR:R6 x z=z^6*P6 x z⁻¹:=by
    unfold R6 P6
    field_simp [hz0] <;> ring
  rw [hR]
  exact mul_ne_zero (pow_ne_zero _ hz0) (P6_good x hx0 hx z⁻¹ hi).1

def actualComplement (p:S4) (θ:ℝ) : ℂ :=
  ((A38.qsp 3 θ (A38.extend p) 0 0).re:ℂ)+
    Complex.I*((A38.qsp 3 θ (A38.extend p) 0 1).im:ℂ)

theorem actualComplement_ref (α θ:ℝ) :
    actualComplement (phaseRef α) θ=complement α θ := by
  simp [actualComplement,phaseRef,complement,physState,A38.state_physical,
    A38.coordMat,Complex.mul_re,Complex.mul_im]

/-- Source maximal convention written directly with the full physical
matrix and a normalized real-coefficient complementary polynomial.
R6 has leading coefficient 1. The positive leading factor and condition
on every complex point outside the open unit disk fix the maximal choice. -/
theorem physical_maximal_reference (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    0<Real.cos α^7 ∧
    (∀ z:ℂ,1≤‖z‖→R6 ((Real.sin α/Real.cos α)^2) z≠0) ∧
    (∀ θ:ℝ,(zAt θ)^3*actualComplement (phaseRef α) θ=
      (Real.cos α:ℂ)^7*R6 ((Real.sin α/Real.cos α)^2) (zAt θ)) := by
  have hc:=path_cos_pos α h0 hα
  refine ⟨pow_pos hc _,fun z hz=>R6_outside_nonzero _ (sq_nonneg _) (path_x_lt α h0 hα) z hz,?_⟩
  intro θ
  rw [actualComplement_ref,complement_factor α θ hc.ne']
  have hz:zAt θ≠0:=by
    intro he;have hh:=zAt_mul_zbar θ;rw [he,zero_mul] at hh;norm_num at hh
  have hbar:zbarAt θ=(zAt θ)⁻¹:=by
    calc
      _ = ((zAt θ)⁻¹*zAt θ)*zbarAt θ:=by rw [inv_mul_cancel₀ hz,one_mul]
      _ = _:=by rw [mul_assoc,zAt_mul_zbar θ,mul_one]
  rw [hbar]
  unfold P6 R6
  field_simp [hz] <;> ring


/-- Literal complex polynomial for the positive inside-root complementary
factor.  Its coefficients are real and its assigned degree is genuinely six. -/
def reversedPolynomial (x:ℝ) : Polynomial ℂ :=
  Polynomial.monomial 0 ((-x:ℝ):ℂ)+
  Polynomial.monomial 1 ((-(2*x+4*x^2):ℝ):ℂ)+
  Polynomial.monomial 2 ((x-3*x^2-3*x^3:ℝ):ℂ)+
  Polynomial.monomial 3 ((4*x^2:ℝ):ℂ)+
  Polynomial.monomial 4 ((-(x+2*x^2):ℝ):ℂ)+
  Polynomial.monomial 5 ((2*x:ℝ):ℂ)+Polynomial.monomial 6 1

theorem reversedPolynomial_eval (x:ℝ) (z:ℂ) : (reversedPolynomial x).eval z=R6 x z := by
  simp only [reversedPolynomial,R6,Polynomial.eval_add,Polynomial.eval_monomial,Complex.ofReal_one]

theorem reversedPolynomial_coeff_six (x:ℝ) : (reversedPolynomial x).coeff 6=1 := by
  norm_num [reversedPolynomial,Polynomial.coeff_add,Polynomial.coeff_monomial]

theorem reversedPolynomial_coeff_above (x:ℝ) (n:ℕ) (hn:6<n) :
    (reversedPolynomial x).coeff n=0 := by
  simp only [reversedPolynomial,Polynomial.coeff_add,Polynomial.coeff_monomial,Finsupp.single_apply]
  split_ifs <;> simp_all <;> omega

def maximalPolynomial (α:ℝ) : Polynomial ℂ :=
  Polynomial.C ((Real.cos α:ℂ)^7)*reversedPolynomial ((Real.sin α/Real.cos α)^2)

theorem maximalPolynomial_eval (α:ℝ) (z:ℂ) :
    (maximalPolynomial α).eval z=(Real.cos α:ℂ)^7*
      R6 ((Real.sin α/Real.cos α)^2) z := by
  rw [maximalPolynomial,Polynomial.eval_mul,Polynomial.eval_C,reversedPolynomial_eval]

theorem maximalPolynomial_degree (α:ℝ) (hc:0<Real.cos α) :
    (maximalPolynomial α).natDegree=6 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [maximalPolynomial,Polynomial.coeff_C_mul,reversedPolynomial_coeff_above _ _ hn,mul_zero]
  · rw [maximalPolynomial,Polynomial.coeff_C_mul,reversedPolynomial_coeff_six,mul_one]
    exact pow_ne_zero _ (by exact_mod_cast hc.ne')

/-- Exact normalized inside-root criterion from the source maximal convention.
The polynomial is in the reduced circle variable z=w². -/
def PhysicalMaximal (p:S4) : Prop :=
  ∃ P:Polynomial ℂ,
    P.natDegree=6 ∧ P.leadingCoeff.im=0 ∧ 0<P.leadingCoeff.re ∧
    (∀ n:ℕ,(P.coeff n).im=0) ∧
    (∀ z:ℂ,1≤‖z‖→P.eval z≠0) ∧
    (∀ θ:ℝ,P.eval (zAt θ)=(zAt θ)^3*actualComplement p θ)

theorem phaseRef_physical_maximal (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    PhysicalMaximal (phaseRef α) := by
  have hc:=path_cos_pos α h0 hα
  obtain ⟨hc7,ho,hp⟩:=physical_maximal_reference α h0 hα
  let P:=maximalPolynomial α
  have hD:P.natDegree=6:=maximalPolynomial_degree α hc
  have hL:P.leadingCoeff=(Real.cos α:ℂ)^7:=by
    rw [Polynomial.leadingCoeff,hD]
    change (maximalPolynomial α).coeff 6=_
    rw [maximalPolynomial,Polynomial.coeff_C_mul,reversedPolynomial_coeff_six,mul_one]
  have him:∀ n:ℕ,(P.coeff n).im=0:=by
    intro n
    change ((maximalPolynomial α).coeff n).im=0
    simp only [maximalPolynomial,Polynomial.coeff_C_mul,reversedPolynomial,
      Polynomial.coeff_add,Polynomial.coeff_monomial,Finsupp.single_apply,Complex.mul_im,
      Complex.add_im,Complex.add_re,←Complex.ofReal_pow,Complex.ofReal_im,
      Complex.ofReal_re,Complex.one_re,Complex.one_im]
    split_ifs <;> simp [Complex.mul_im,←Complex.ofReal_pow]
  refine ⟨P,hD,?_,?_,him,?_,?_⟩
  · rw [hL,←Complex.ofReal_pow,Complex.ofReal_im]
  · rw [hL,←Complex.ofReal_pow,Complex.ofReal_re]
    exact hc7
  · intro z hz
    change (maximalPolynomial α).eval z≠0
    rw [maximalPolynomial_eval]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hc.ne')) (ho z hz)
  · intro θ
    change (maximalPolynomial α).eval (zAt θ)=_
    rw [maximalPolynomial_eval]
    exact (hp θ).symm

theorem target_uniform_gap (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    ∃ B:ℝ,B<1 ∧ ∀ x∈Set.Icc (-1:ℝ) 1,
      |(A38.targetPoly 3 (target α)).eval x|≤B := by
  let f:ℝ→ℝ:=fun x=>|(A38.targetPoly 3 (target α)).eval x|
  have hc:Continuous f:=(A38.targetPoly 3 (target α)).continuous.abs
  obtain ⟨x,hx,hmax⟩:=
    (isCompact_Icc : IsCompact (Set.Icc (-1:ℝ) 1)).exists_isMaxOn
      ⟨0,by constructor <;> norm_num⟩ hc.continuousOn
  exact ⟨f x,target_strict α h0 hα x hx,fun y hy=>hmax hy⟩

/-- Full physical-maximal FPI failure at degree six: the actual source
iteration started at zero has a strictly admissible even target, and it
stays a positive distance from every maximal phase-period representative.
In fact no subsequence of its full physical matrices converges pointwise
to the maximal complementary branch. There is no assertion that the
residual cannot converge to zero on a non-maximal branch. -/
theorem fpi_failure_physical_maximal_degree_six :
    ∃ α:ℝ,0<α ∧ α<Real.pi/6 ∧
      (A38.targetPoly 3 (target α)).natDegree=6 ∧
      (∀ x:ℝ,(A38.targetPoly 3 (target α)).eval (-x)=
        (A38.targetPoly 3 (target α)).eval x) ∧
      (∃ B:ℝ,B<1 ∧ ∀ x∈Set.Icc (-1:ℝ) 1, |(A38.targetPoly 3 (target α)).eval x|≤B) ∧
      target α=A38.coeffMap 3 (phaseRef α) ∧
      PhysicalMaximal (phaseRef α) ∧
      0<Real.cos α^7 ∧
      (∀ z:ℂ,1≤‖z‖→R6 ((Real.sin α/Real.cos α)^2) z≠0) ∧
      (∀ θ:ℝ,(zAt θ)^3*actualComplement (phaseRef α) θ=
        (Real.cos α:ℂ)^7*R6 ((Real.sin α/Real.cos α)^2) (zAt θ)) ∧
      ∃ δ:ℝ,0<δ ∧
        (∀ n:ℕ,∀ k:Fin 4→ℤ,δ≤‖fpi α n-(phaseRef α+period4 k)‖) ∧
        (∀ s:ℕ→ℕ, ¬(∀ θ:ℝ,Tendsto
          (fun n=>A38.qsp 3 θ (A38.extend (fpi α (s n)))) atTop
          (𝓝 (A38.qsp 3 θ (A38.extend (phaseRef α)))))) := by
  obtain ⟨α,hα0,hαstar,hbad⟩:=connected_counterexample alphaStar star_pos star_lt_pi bad_end
  have hα:=hαstar.trans_lt star_lt_pi
  unfold CloseToLattice at hbad
  push Not at hbad
  obtain ⟨ε,hε,hsep⟩:=hbad
  obtain ⟨hC,houter,hpoly⟩:=physical_maximal_reference α hα0.le hα
  have hSep:=physical_lift_separation α ε hsep
  have hδ:0<ε/4:=by positivity
  exact ⟨α,hα0,hα,target_degree_six α hα0 hα,
    A38.targetPoly_even 3 (target α),target_uniform_gap α hα0.le hα,rfl,
    phaseRef_physical_maximal α hα0.le hα,hC,houter,hpoly,ε/4,hδ,hSep,no_physical_subsequence α _ hα0.le hα hδ hSep⟩

#print axioms winding_event
#print axioms maximal_physical_only_lifts
#print axioms fpi_failure_physical_maximal_degree_six
end
end A38FPI
