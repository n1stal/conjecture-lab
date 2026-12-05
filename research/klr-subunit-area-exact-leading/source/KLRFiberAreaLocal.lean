module
public import KLRFiberAreaNet
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset MeasureTheory Metric Set
open scoped BigOperators Classical ENNReal

/-- On the preimage of any compact regular-value set, a single uniform
radius suffices for the actual derivative comparison and fibre separation. -/
theorem compact_fiber_locality (P : Polynomial ℂ) (hdeg : 0<P.natDegree)
    {K : Set ℂ} (hK : IsCompact K) (hreg : ∀ w ∈ K, RegularValue P w) :
    ∃ d ε : ℝ, 0<d  ∧  0<ε  ∧  ∀ z : ℂ, P.eval z ∈ K  → 
      d ≤ ‖P.derivative.eval z‖  ∧ 
      (∀ y : ℂ, dist y z<ε  → 
        ‖P.eval y-P.eval z‖  ≤  2*‖P.derivative.eval z‖*dist y z)  ∧ 
      (∀ y : ℂ, dist y z<ε  →  P.eval y=P.eval z  →  y=z) := by
  classical
  let E : Set ℂ := P.eval ⁻¹' K
  have hEc : IsCompact E :=
    (P.isProperMap_eval (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)).isCompact_preimage hK
  have hnz (z : ℂ) (hz:z ∈ E) : P.derivative.eval z ≠ 0 :=
    hreg _ hz z rfl
  by_cases hE : E.Nonempty
  · obtain ⟨z₀,hz₀,hmin⟩ := hEc.exists_isMinOn hE
      (P.derivative.continuous.norm.continuousOn)
    let d := ‖P.derivative.eval z₀‖
    have hd:0<d := norm_pos_iff.mpr (hnz z₀ hz₀)
    have hdle (z:ℂ) (hz:z ∈ E) : d ≤ ‖P.derivative.eval z‖ :=
      isMinOn_iff.mp hmin z hz
    obtain ⟨R,hR⟩ := hEc.isBounded.subset_closedBall (0:ℂ)
    let B : Set ℂ := Metric.closedBall 0 (R+1)
    have hB : IsCompact B := isCompact_closedBall _ _
    have huni := hB.uniformContinuousOn_of_continuous P.derivative.continuous.continuousOn
    obtain ⟨δ,hδ,hvar⟩ := Metric.uniformContinuousOn_iff.mp huni (d/2) (by positivity)
    let ε := min δ 1/2
    have he:0<ε := div_pos (lt_min hδ zero_lt_one) (by norm_num)
    have heδ:ε<δ := by
      dsimp [ε]
      have h1:= min_le_left δ (1:ℝ)
      linarith
    have he1:ε ≤ 1 := by
      dsimp [ε]
      have h1:= min_le_right δ (1:ℝ)
      linarith
    refine ⟨d,ε,hd,he,?_⟩
    intro z hz
    have hzE:z ∈ E:=hz
    have hdZ:=hdle z hzE
    have hzB:z ∈ B := by
      have hzR := hR hzE
      rw [Metric.mem_closedBall,dist_zero_right] at hzR
      show dist z 0 ≤ R+1
      rw [dist_zero_right]; linarith
    have hnear (u:ℂ) (hu:dist u z<ε) :
        ‖P.derivative.eval u-P.derivative.eval z‖ ≤ d/2 := by
      have huB:u ∈ B := by
        have hzR := hR hzE
        rw [Metric.mem_closedBall] at hzR
        show dist u 0 ≤ R+1
        have htri:=dist_triangle u z 0
        linarith
      have hlt := hvar u huB z hzB (hu.trans heδ)
      exact (by simpa only [dist_eq_norm] using hlt.le)
    let Q : Polynomial ℂ := P-C (P.derivative.eval z)*X
    let f : ℂ → ℂ := Q.eval
    have hf (u:ℂ) :
        HasDerivAt f (P.derivative.eval u-P.derivative.eval z) u := by
      have heval : Q.derivative.eval u=P.derivative.eval u-P.derivative.eval z:=by
        simp [Q,Polynomial.derivative_sub,Polynomial.derivative_mul]
      rw [←heval]
      exact Q.hasDerivAt u
    have hlin (y:ℂ) (hy:dist y z<ε) :
        ‖P.eval y-P.eval z-P.derivative.eval z*(y-z)‖ ≤ (d/2)*dist y z := by
      have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f:=f) (f':=fun u=>P.derivative.eval u-P.derivative.eval z)
        (s:=Metric.ball z ε) (fun u hu => (hf u).hasDerivWithinAt)
        (fun u hu => hnear u hu) (convex_ball z ε)
        (Metric.mem_ball_self he) hy
      have hEq : f y-f z=P.eval y-P.eval z-P.derivative.eval z*(y-z) := by
        simp [f,Q]; ring
      rw [hEq] at H
      simpa only [dist_eq_norm] using H
    refine ⟨hdZ,?_,?_⟩
    · intro y hy
      have h := hlin y hy
      have htri : ‖P.eval y-P.eval z‖ ≤ 
          ‖P.eval y-P.eval z-P.derivative.eval z*(y-z)‖+
          ‖P.derivative.eval z*(y-z)‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (P.eval y-P.eval z-P.derivative.eval z*(y-z))
            (P.derivative.eval z*(y-z))
      rw [norm_mul,show ‖y-z‖=dist y z from (dist_eq_norm y z).symm] at htri
      have hdhalf : d/2 ≤ ‖P.derivative.eval z‖ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hdhalf (dist_nonneg (x:=y) (y:=z))
      calc
        ‖P.eval y-P.eval z‖ ≤
            ‖P.eval y-P.eval z-P.derivative.eval z*(y-z)‖+
              ‖P.derivative.eval z‖*dist y z := htri
        _ ≤ (d/2)*dist y z+‖P.derivative.eval z‖*dist y z :=
          add_le_add h le_rfl
        _ ≤ ‖P.derivative.eval z‖*dist y z+
              ‖P.derivative.eval z‖*dist y z := add_le_add hmul le_rfl
        _ = 2*‖P.derivative.eval z‖*dist y z := by ring
    · intro y hy hpy
      by_contra hne
      have h := hlin y hy
      rw [hpy,sub_self,zero_sub,norm_neg,norm_mul,show ‖y-z‖=dist y z from (dist_eq_norm y z).symm] at h
      have hypos : 0<dist y z := dist_pos.mpr hne
      have hnorm : ‖P.derivative.eval z‖ ≤ d/2 := by
        exact (le_of_mul_le_mul_right h hypos)
      linarith
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro z hz
    exact False.elim (hE ⟨z,hz⟩)

#print axioms compact_fiber_locality
end KLR2025
