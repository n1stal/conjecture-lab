module
public import TailChebPhase
public import TailEnvelope
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex Metric
open scoped BigOperators Classical ENNReal Topology Polynomial
open Erdos1991Cesaro

/-- Original real superlevel measure is at most its true angular preimage measure.
Cosine's Jacobian is at most one. The exceptional endpoint x=1 is a null singleton. -/
theorem tailMeasure_le_angle (A:ℝ) (p:ℝ[X]) :
    tailMeasure A p≤thetaMass {θ:ℝ | A< |p.eval (Real.cos θ)| } := by
  let S : Set ℝ := {θ:ℝ | θ∈Set.Ioc 0 Real.pi ∧ A< |p.eval (Real.cos θ)| }
  let T : Set ℝ := {x:ℝ | x∈Set.Icc (-1) 1 ∧ A< |p.eval x| }
  have hS : MeasurableSet S :=
    measurableSet_Ioc.inter (measurableSet_lt measurable_const (p.continuous.comp Real.continuous_cos).abs.measurable)
  have him : Real.cos '' S=T\{1} := by
    ext x
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      refine ⟨⟨Real.cos_mem_Icc _,hθ.2⟩,?_⟩
      have hlt : Real.cos θ<1 := by
        have he := Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
          (show θ∈Set.Icc 0 Real.pi from ⟨hθ.1.1.le,hθ.1.2⟩) hθ.1.1
        simpa using he
      exact fun h=>hlt.ne (Set.mem_singleton_iff.mp h)
    · intro hx
      have hx' : -1≤x ∧ x≤1:=hx.1.1
      have hlt : x<1:=lt_of_le_of_ne hx'.2 (fun he=>hx.2 (Set.mem_singleton_iff.mpr he))
      refine ⟨Real.arccos x,⟨⟨Real.arccos_pos.mpr hlt,Real.arccos_le_pi x⟩,?_⟩,
        Real.cos_arccos hx'.1 hx'.2⟩
      rw [Real.cos_arccos hx'.1 hx'.2]
      exact hx.1.2
  have hsub : S⊆Set.Icc 0 Real.pi := fun θ hθ=>⟨hθ.1.1.le,hθ.1.2⟩
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun θ _=>(Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono hsub) (fun _=> (1:ℝ≥0∞))
  simp only [mul_one,abs_neg,lintegral_const,Measure.restrict_apply_univ,one_mul] at hJ
  have hineq : volume (Real.cos '' S)≤volume S := by
    rw [hJ]
    calc
      _≤∫⁻ θ in S,(1:ℝ≥0∞) := by
        apply lintegral_mono
        intro θ
        rw [←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.abs_sin_le_one _)
      _=volume S:=by simp [lintegral_const,Measure.restrict_apply_univ]
  have hfin : volume S≠⊤:=measure_ne_top_of_subset hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hreal : volume.real (Real.cos '' S)≤volume.real S:=ENNReal.toReal_mono hfin hineq
  have h1zero : volume.real ({1}:Set ℝ)=0 := by rw [measureReal_def,Real.volume_singleton,ENNReal.toReal_zero]
  have h1fin : volume ({1}:Set ℝ)≠⊤ := by rw [Real.volume_singleton]; exact ENNReal.zero_ne_top
  rw [him,measureReal_sdiff_null h1zero h1fin] at hreal
  have hSsub : S⊆Set.Ioc 0 (2*Real.pi) := fun θ hθ=>⟨hθ.1.1,by linarith [hθ.1.2,Real.pi_pos]⟩
  have he : thetaMass S=volume.real S := by
    rw [thetaMass_of_measurable hS,Set.inter_eq_left.mpr hSsub]
  rw [←he] at hreal
  exact hreal.trans (thetaMass_mono (fun θ hθ=>hθ.2))

/-- All admissible real polynomials on every sufficiently large first-kind
Chebyshev row obey the matched square-root exponential tail. -/
theorem cheb_tailMeasure_upper :
    ∃ C A0:ℝ, 0<C ∧ 0<A0 ∧ ∀ A≥A0, ∀ n:ℕ, 7≤n →
      ∀ p:ℝ[X], admissibleTail (chebRow n) p →
        tailMeasure A p≤C*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A) := by
  let D:=20*Real.pi+20
  let P:=32*Real.pi*Real.exp ((Real.pi/2)*40)*
    (1+∑' k:ℕ,((k:ℝ)+1)*(Real.exp (-(Real.pi/2)))^k)
  let C:=4*P*Real.exp ((Real.pi/2)*D)
  have hP:0<P:=by
    have h : 0≤∑' k:ℕ,((k:ℝ)+1)*(Real.exp (-(Real.pi/2)))^k := tsum_nonneg fun _=>by positivity
    dsimp [P]
    positivity
  have hD:0<D:=by dsimp [D]; positivity
  refine ⟨C,2*D,by dsimp [C]; positivity,by positivity,?_⟩
  intro A hA n hn p hp
  have hn0:0<n:=by omega
  let B:=A-D
  have hB:0<B:=by dsimp [B]; linarith
  have hA0:0<A:=by linarith
  let q : Fin (n+n)→ℝ := chebReflectData p
  have hq:∀i,|q i|≤1:=chebReflectData_abs hp
  let S : Set ℝ := {θ:ℝ | A< |p.eval (Real.cos θ)| }
  let U (i:Fin (n+n)) : Set ℝ := {θ:ℝ | θ∈chebCell n i.val ∧
      B<chebProfile q i*|Real.cos ((n:ℝ)*θ)| }
  have hS:MeasurableSet S:=measurableSet_lt measurable_const
    (p.continuous.comp Real.continuous_cos).abs.measurable
  have hrestrict : thetaMass S=thetaMass (S∩Set.Ioc 0 (2*Real.pi)) := by
    rw [thetaMass_of_measurable hS,thetaMass_of_measurable (hS.inter measurableSet_Ioc)]
    simp [Set.inter_assoc]
  have hcover : S∩Set.Ioc 0 (2*Real.pi)⊆⋃i:Fin (n+n),U i := by
    intro θ hθ
    obtain ⟨i,hi⟩:=chebCells_cover hn0 hθ.2
    apply Set.mem_iUnion.mpr
    refine ⟨i,hi,?_⟩
    have hcomparison:=cheb_upper_comparison hn p hp θ
    have hprofile:|chebV n q θ|≤chebProfile q i:=(chebProfile_bounds hn q hq i hi).1
    have he:=mul_le_mul_of_nonneg_left hprofile (abs_nonneg (Real.cos ((n:ℝ)*θ)))
    have hlarge : A< |p.eval (Real.cos θ)| := hθ.1
    dsimp [B,D]
    linarith
  have hsum : thetaMass S≤∑ i:Fin (n+n),thetaMass (U i) := by
    rw [hrestrict]
    exact (thetaMass_mono hcover).trans (measureReal_iUnion_fintype_le U)
  have hphase : ∀i:Fin (n+n),thetaMass (U i)≤
      2*chebH n/Real.sqrt B*Real.sqrt (max 0 (chebProfile q i-B)) := by
    intro i
    exact chebPhase_cell hn0 i hB (by dsimp [chebProfile]; positivity)
  obtain ⟨P',hP',hEx,hPdef⟩:=chebProfile_excess hn q hq B
  have hP_eq:P'=P:=hPdef
  rw [hP_eq] at hEx
  have hangle : thetaMass S≤2*(Real.sqrt B)⁻¹*P*Real.exp (-(Real.pi/2)*B) := by
    calc
      _≤∑ i:Fin (n+n),thetaMass (U i):=hsum
      _≤∑ i:Fin (n+n),2*chebH n/Real.sqrt B*Real.sqrt (max 0 (chebProfile q i-B)) :=
        Finset.sum_le_sum fun i _=>hphase i
      _=2*(Real.sqrt B)⁻¹*(∑ i:Fin (n+n),chebH n*Real.sqrt (max 0 (chebProfile q i-B))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _≤_:=by
        have he:=mul_le_mul_of_nonneg_left hEx (by positivity :0≤2*(Real.sqrt B)⁻¹)
        exact he.trans_eq (by ring)
  have hsqrt : (Real.sqrt B)⁻¹≤2*(Real.sqrt A)⁻¹ := by
    rw [←one_div,←one_div,mul_one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.2 hB) (Real.sqrt_pos.2 hA0)).2
    have hsqB:=Real.sq_sqrt hB.le
    have hsqA:=Real.sq_sqrt hA0.le
    nlinarith [Real.sqrt_nonneg B,Real.sqrt_nonneg A,show A≤2*B by dsimp [B]; linarith]
  have hexp : Real.exp (-(Real.pi/2)*B)=Real.exp ((Real.pi/2)*D)*Real.exp (-(Real.pi/2)*A) := by
    rw [←Real.exp_add]
    congr 1
    dsimp [B]; ring
  calc
    _≤thetaMass S:=tailMeasure_le_angle A p
    _≤2*(Real.sqrt B)⁻¹*P*Real.exp (-(Real.pi/2)*B):=hangle
    _≤C*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A):=by
      rw [hexp]
      dsimp [C]
      have he:=mul_le_mul_of_nonneg_right hsqrt (show 0≤2*P*
        (Real.exp ((Real.pi/2)*D)*Real.exp (-(Real.pi/2)*A)) by positivity)
      nlinarith

theorem rowTail_cheb_upper :
    ∃ C A0:ℝ, 0<C ∧ 0<A0 ∧ ∀ A≥A0, ∀ᶠ n:ℕ in atTop,
      rowTail (Erdos1991Cesaro.chebRow n) A≤C*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A) := by
  obtain ⟨C,A0,hC,hA0,h⟩:=cheb_tailMeasure_upper
  refine ⟨C,A0,hC,hA0,?_⟩
  intro A hA
  filter_upwards [eventually_ge_atTop (7:ℕ)] with n hn
  exact rowTail_le_of_bound (by omega) (chebRow n) A _
    (fun p hp=>h A hA n hn p hp)

#print axioms rowTail_cheb_upper
end Erdos1968Tail
