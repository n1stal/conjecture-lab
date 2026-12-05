module
public import KLRFiberAreaLocal

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset MeasureTheory Metric Set
open scoped BigOperators Classical ENNReal

private lemma mem_fiber_eval (P:Polynomial ℂ) (hdeg:0<P.natDegree)
    {w z:ℂ} (hz:z ∈ fiberRoots P w) : P.eval z=w := by
  have hpw : P-C w ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at hdeg
    simp at hdeg
  change z ∈ (P-C w).roots.toFinset at hz
  have hr : (P-C w).IsRoot z :=
    (Polynomial.mem_roots hpw).mp (Multiset.mem_toFinset.mp hz)
  apply sub_eq_zero.mp
  simpa [Polynomial.IsRoot.def] using hr

/-- Actual planar area lower bound from regular inverse-fibre derivative
mass, by finite compact packing of disjoint source balls. No inverse
selection, integral or Jacobian assumption occurs in the endpoint. -/
theorem fiber_area_lower_constant (P:Polynomial ℂ) (hdeg:0<P.natDegree)
    {s L:ℝ} (hs:0<s) (hL:0 ≤ L)
    (hbound:∀ w:ℂ, ‖w‖<s  →  RegularValue P w  → 
      L ≤ ∑ z ∈ fiberRoots P w, (‖P.derivative.eval z‖)⁻¹^2)
    (hfin:volume (evalLemSet P s) ≠ ⊤) :
    L*Real.pi*s^2/512 ≤ evalLemArea P s := by
  classical
  obtain ⟨K,hK,hKdisk,hreg,hKarea⟩ := compact_regular_core P hdeg hs
  obtain ⟨d,ε,hd,he,hloc⟩ := compact_fiber_locality P hdeg hK hreg
  let r:ℝ:=min (s/2) (ε*d)
  have hr:0<r:=lt_min (by positivity) (mul_pos he hd)
  have hrs:r ≤ s/2:=min_le_left _ _
  have hre:r ≤ ε*d:=min_le_right _ _
  obtain ⟨S,hSK,hsep,hcover⟩:=compact_separated_net hK hr
  let ρ (z:ℂ):ℝ:=r/(4*‖P.derivative.eval z‖)
  let U (w:ℂ):Set ℂ:=⋃ z ∈ fiberRoots P w,Metric.ball z (ρ z)
  have hwK (w:ℂ) (hw:w ∈ S):w ∈ K:=hSK hw
  have hwbound (w:ℂ) (hw:w ∈ S):‖w‖ ≤ s/2:=by
    simpa [Metric.mem_closedBall,dist_zero_right] using hKdisk (hwK w hw)
  have hzK (w:ℂ) (hw:w ∈ S) (z:ℂ) (hz:z ∈ fiberRoots P w):
      P.eval z ∈ K:=by rw [mem_fiber_eval P hdeg hz];exact hwK w hw
  have hdZ (w:ℂ) (hw:w ∈ S) (z:ℂ) (hz:z ∈ fiberRoots P w):
      d ≤ ‖P.derivative.eval z‖ := (hloc z (hzK w hw z hz)).1
  have hρpos (w:ℂ) (hw:w ∈ S) (z:ℂ) (hz:z ∈ fiberRoots P w):0<ρ z:=by
    dsimp [ρ]
    exact div_pos hr (mul_pos (by norm_num) (hd.trans_le (hdZ w hw z hz)))
  have hρle (w:ℂ) (hw:w ∈ S) (z:ℂ) (hz:z ∈ fiberRoots P w):ρ z ≤ ε/4:=by
    dsimp [ρ]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4)
      (hd.trans_le (hdZ w hw z hz)))).mpr
    have hmul:=mul_le_mul_of_nonneg_left (hdZ w hw z hz) he.le
    nlinarith
  have hmap (w:ℂ) (hw:w ∈ S) (y:ℂ) (hy:y ∈ U w):
      P.eval y ∈ Metric.ball w (r/2):=by
    simp only [U,Set.mem_iUnion] at hy
    obtain ⟨z,hz,hyz⟩:=hy
    have hdy:dist y z<ρ z:=hyz
    have hye:dist y z<ε:=hdy.trans_le ((hρle w hw z hz).trans (by linarith))
    have hdpos:0<‖P.derivative.eval z‖:=hd.trans_le (hdZ w hw z hz)
    have hlocal:‖P.eval y-P.eval z‖ ≤ 2*‖P.derivative.eval z‖*dist y z:=
      (hloc z (hzK w hw z hz)).2.1 y hye
    rw [Metric.mem_ball,dist_eq_norm,←mem_fiber_eval P hdeg hz]
    calc
      ‖P.eval y-P.eval z‖ ≤ 2*‖P.derivative.eval z‖*dist y z:=hlocal
      _ <2*‖P.derivative.eval z‖*ρ z:=
        mul_lt_mul_of_pos_left hdy (by positivity)
      _ =r/2:=by dsimp [ρ];field_simp <;> ring
  have hUE (w:ℂ) (hw:w ∈ S):U w ⊆ evalLemSet P s:=by
    intro y hy
    have h:=hmap w hw y hy
    rw [Metric.mem_ball,dist_eq_norm] at h
    change ‖P.eval y‖<s
    have ht := norm_add_le (P.eval y-w) w
    rw [sub_add_cancel] at ht
    linarith [hwbound w hw]
  have hUo (w:ℂ):IsOpen (U w):=isOpen_biUnion fun z hz=>isOpen_ball
  have hfib_disj (w:ℂ) (hw:w ∈ S):
      Set.PairwiseDisjoint (↑(fiberRoots P w):Set ℂ) (fun z=>Metric.ball z (ρ z)):=by
    intro z hz y hy hne
    have hzz: P.eval z=w:=mem_fiber_eval P hdeg hz
    have hyy: P.eval y=w:=mem_fiber_eval P hdeg hy
    have hsep':ε ≤ dist z y:=by
      by_contra! hlt
      have hzy:dist y z<ε:=by rwa [dist_comm]
      have heq: y=z:=(hloc z (hzK w hw z hz)).2.2 y hzy (hyy.trans hzz.symm)
      exact hne heq.symm
    apply Metric.ball_disjoint_ball
    have h1:=hρle w hw z hz
    have h2:=hρle w hw y hy
    linarith
  have hUarea (w:ℂ) (hw:w ∈ S):
      Real.pi*r^2/16*L ≤ volume.real (U w):=by
    have heq : volume.real (U w)=∑ z ∈ fiberRoots P w,volume.real (Metric.ball z (ρ z)):=
      measureReal_biUnion_finset (hfib_disj w hw) (fun z hz=>isOpen_ball.measurableSet)
        (fun z hz=>measure_ne_top_of_subset
          (by
            intro y hy
            apply hUE w hw
            simp only [U,Set.mem_iUnion]
            exact ⟨z,hz,hy⟩) hfin)
    rw [heq]
    have hsum : (∑ z ∈ fiberRoots P w,volume.real (Metric.ball z (ρ z))) =
        Real.pi*r^2/16*(∑ z ∈ fiberRoots P w,(‖P.derivative.eval z‖)⁻¹^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      change (volume (Metric.ball z (ρ z))).toReal=_
      rw [volume_ball_real _ (hρpos w hw z hz).le]
      dsimp [ρ]
      have hdpos:0<‖P.derivative.eval z‖:=hd.trans_le (hdZ w hw z hz)
      field_simp
      ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left
      (hbound w (lt_of_le_of_lt (hwbound w hw) (by linarith)) (hreg w (hwK w hw)))
      (by positivity)
  have hpair : Set.PairwiseDisjoint (↑S:Set ℂ) U:=by
    intro w hw v hv hne
    apply Set.disjoint_left.mpr
    intro y hy h'y
    have h1:=hmap w hw y hy
    have h2:=hmap v hv y h'y
    rw [Metric.mem_ball] at h1 h2
    have hdist:=hsep w hw v hv hne
    have ht:=dist_triangle w (P.eval y) v
    rw [dist_comm w (P.eval y)] at ht
    linarith
  have hsub : (⋃ w ∈ S,U w) ⊆ evalLemSet P s:=by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨w,hw,hy⟩:=hy
    exact hUE w hw hy
  have hall : (∑ w ∈ S,volume.real (U w)) ≤ evalLemArea P s:=by
    rw [←measureReal_biUnion_finset hpair (fun w hw=>(hUo w).measurableSet)
      (fun w hw=>measure_ne_top_of_subset (hUE w hw) hfin)]
    exact measureReal_mono hsub hfin
  have hlow : (S.card:ℝ)*(Real.pi*r^2/16*L) ≤ ∑ w ∈ S,volume.real (U w):=by
    simpa [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=S) (f:=fun _=>Real.pi*r^2/16*L)
        (g:=fun w=>volume.real (U w)) (fun w hw=>hUarea w hw))
  have hKcover := hKarea.trans hcover
  have hmul := mul_le_mul_of_nonneg_right hKcover hL
  nlinarith [hlow.trans hall]

#print axioms fiber_area_lower_constant
end KLR2025
