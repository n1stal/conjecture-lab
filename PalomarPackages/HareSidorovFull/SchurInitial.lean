module

public import SchurBridge

@[expose] public section

open Polynomial Set Metric
namespace SchurPisot

private theorem reverse_linear (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [show revAt 1 0 = 1 by rfl]; simp
  · rw [show revAt 1 1 = 0 by rfl]; simp [coeff_one]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_one, coeff_X]

/-- A monic polynomial with all its roots in the open disk has no roots of its
    reciprocal in the closed disk. -/
theorem reciprocal_nonzero (Q : ℂ[X]) (hm : Q.Monic)
    (hsmall : ∀ z, Q.IsRoot z → ‖z‖<1) (z : ℂ) (hz : ‖z‖≤1) :
    Q.reverse.eval z ≠ 0 := by
  by_cases hz0 : z=0
  · subst z
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse,hm.leadingCoeff]
    exact one_ne_zero
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have e := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ Q
  rw [invOf_eq_inv,inv_inv] at e
  simp only [eval₂_id] at e
  intro h
  have hroot := e.mp h
  have hn := hsmall z⁻¹ hroot
  rw [norm_inv] at hn
  have hp := norm_pos_iff.mpr hz0
  have hge : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hp).mpr hz
  linarith

/-- The reverse polynomial has the same modulus on the unit circle when the
    coefficients are real. -/
theorem reciprocal_circle_norm (Q : ℂ[X]) (hreal : Q.map (starRingEnd ℂ)=Q)
    (z : ℂ) (hz : ‖z‖=1) : ‖Q.reverse.eval z‖=‖Q.eval z‖ := by
  have hz0 : z≠0 := by intro h; simp [h] at hz
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ Q
  rw [invOf_eq_inv,inv_inv] at e
  simp only [eval₂_id] at e
  have hn := congrArg norm e
  rw [norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one] at hn
  rw [Complex.inv_eq_conj hz] at hn
  have hconj := eval_map_apply (p:=Q) (starRingEnd ℂ) z
  rw [hreal] at hconj
  rw [hconj,Complex.norm_conj] at hn
  exact hn

/-- The quotient -s Q / Q^* is Schur on the disk for any monic real
    polynomial with roots in the disk and any scalar s of norm one. -/
theorem root_ratio_schur (Q : ℂ[X]) (s : ℂ) (hm : Q.Monic)
    (hreal : Q.map (starRingEnd ℂ)=Q)
    (hsmall : ∀ z, Q.IsRoot z → ‖z‖<1) (hs : ‖s‖=1) :
    DiskSchur (fun z => (C (-s)*Q).eval z / Q.reverse.eval z) := by
  let A := C (-s)*Q
  let B := Q.reverse
  have hd : DifferentiableOn ℂ (fun z => A.eval z / B.eval z) (ball 0 1) := by
    apply A.differentiable.differentiableOn.div B.differentiable.differentiableOn
    intro z hz
    exact reciprocal_nonzero Q hm hsmall z (le_of_lt (mem_ball_zero_iff.mp hz))
  refine ⟨hd,?_⟩
  intro z hz
  have hc : ContinuousOn (fun z => A.eval z / B.eval z) (closure (ball 0 1)) := by
    rw [closure_ball (0:ℂ) one_ne_zero]
    apply A.continuous.continuousOn.div B.continuous.continuousOn
    intro w hw
    exact reciprocal_nonzero Q hm hsmall w (mem_closedBall_zero_iff.mp hw)
  have hdc : DiffContOnCl ℂ (fun z => A.eval z / B.eval z) (ball 0 1) := ⟨hd,hc⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
    (z:=z) ?_ (subset_closure (mem_ball_zero_iff.mpr hz))
  intro w hw
  rw [frontier_ball (0:ℂ) one_ne_zero] at hw
  have hw' : ‖w‖=1 := by simpa [mem_sphere,dist_zero_right] using hw
  have hbnz := reciprocal_nonzero Q hm hsmall w (le_of_eq hw')
  change ‖(C (-s)*Q).eval w / Q.reverse.eval w‖ ≤ 1
  rw [eval_mul,eval_C,norm_div,norm_mul,norm_neg,hs,one_mul,
    reciprocal_circle_norm Q hreal w hw']
  exact le_of_eq (div_self (norm_ne_zero_iff.mpr (fun h => hbnz
    (norm_eq_zero.mp ((reciprocal_circle_norm Q hreal w hw').trans (norm_eq_zero.mpr h)) ))))

/-- Remove the unique large real root. The normalized ratio is a rational
    function with real coefficients and no denominator zero on the disk. -/
theorem initial_ratio (P : ℂ[X]) (q : ℝ) (hq : 1<q) (hm : P.Monic)
    (hreal : P.map (starRingEnd ℂ)=P) (hroot : P.IsRoot (q:ℂ))
    (hnodup : P.roots.Nodup)
    (hsmall : ∀ z, P.IsRoot z → z ≠ (q:ℂ) → ‖z‖<1)
    (hs : ‖P.coeff 0‖=1) :
    ∃ A B : ℂ[X],
      DiskSchur (fun z => A.eval z / B.eval z) ∧
      (∀ z : ℂ, ‖z‖<1 → B.eval z≠0) ∧
      (∀ n, (starRingEnd ℂ) (A.coeff n)=A.coeff n) ∧
      (∀ n, (starRingEnd ℂ) (B.coeff n)=B.coeff n) ∧
      (1-C ((1/q:ℝ):ℂ)*X)*A*P.reverse =
        (C ((1/q:ℝ):ℂ)-X)*(C (P.coeff 0)*P)*B ∧
      (∀ z : ℂ, z ≠ (q:ℂ) → P.IsRoot z → A.eval z=0) := by
  obtain ⟨Q,hP⟩ := dvd_iff_isRoot.mpr hroot
  have hQmonic : Q.Monic := by
    have h := hm
    rw [hP,Monic,leadingCoeff_mul,(monic_X_sub_C (q:ℂ)).leadingCoeff,one_mul] at h
    exact h
  have hQreal : Q.map (starRingEnd ℂ)=Q := by
    have h := hreal
    rw [hP,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Complex.conj_ofReal] at h
    exact mul_left_cancel₀ (monic_X_sub_C (q:ℂ)).ne_zero h
  have hroots : P.roots = (q:ℂ) ::ₘ Q.roots := by
    have hn : (X-C (q:ℂ))*Q ≠ 0 := by rw [← hP]; exact hm.ne_zero
    rw [hP,roots_mul hn,roots_X_sub_C,Multiset.singleton_add]
  have hqnot : (q:ℂ)∉Q.roots := by
    rw [hroots,Multiset.nodup_cons] at hnodup
    exact hnodup.1
  have hQsmall : ∀ z, Q.IsRoot z → ‖z‖<1 := by
    intro z hz
    have hzne : z ≠ (q:ℂ) := by
      intro he; subst z
      exact hqnot ((mem_roots hQmonic.ne_zero).mpr hz)
    apply hsmall z _ hzne
    change P.eval z=0
    rw [hP,eval_mul,hz.eq_zero,mul_zero]
  let A := C (-P.coeff 0)*Q
  let B := Q.reverse
  have hPcoeff : ∀ n, (starRingEnd ℂ) (P.coeff n)=P.coeff n := by
    intro n
    have he := congrArg (fun P : ℂ[X] => P.coeff n) hreal
    simpa only [coeff_map] using he
  have hQcoeff : ∀ n, (starRingEnd ℂ) (Q.coeff n)=Q.coeff n := by
    intro n
    have he := congrArg (fun P : ℂ[X] => P.coeff n) hQreal
    simpa only [coeff_map] using he
  refine ⟨A,B,root_ratio_schur Q (P.coeff 0) hQmonic hQreal hQsmall hs,
    fun z hz => reciprocal_nonzero Q hQmonic hQsmall z hz.le,?_,?_,?_,?_⟩
  · intro n
    simp [A,coeff_C_mul,hPcoeff,hQcoeff]
  · intro n
    simp [B,coeff_reverse,hQcoeff]
  · have hrev : P.reverse=(1-C (q:ℂ)*X)*Q.reverse := by
      rw [hP,reverse_mul_of_domain,reverse_linear]
    have hq0 : (q:ℂ)≠0 := by exact_mod_cast (by linarith : q≠0)
    have ha : (((1/q:ℝ):ℂ))*(q:ℂ)=1 := by
      push_cast
      field_simp
    have h₁ : C ((1/q:ℝ):ℂ)-X = C ((1/q:ℝ):ℂ)*(1-C (q:ℂ)*X) := by
      rw [mul_sub,mul_one,← mul_assoc,← C_mul,ha,C_1,one_mul]
    have h₂ : C ((1/q:ℝ):ℂ)*(X-C (q:ℂ)) = -(1-C ((1/q:ℝ):ℂ)*X) := by
      rw [mul_sub,← C_mul,ha,C_1]
      ring
    dsimp [A,B]
    set s : ℂ := P.coeff 0
    rw [hrev,h₁,hP,C_neg]
    calc
      _ = -(1-C ((1/q:ℝ):ℂ)*X)*C s*Q*(1-C (q:ℂ)*X)*Q.reverse := by ring
      _ = _ := by rw [← h₂]; ring
  · intro z hzne hz
    have hz' := hz.eq_zero
    rw [hP,eval_mul,eval_sub,eval_X,eval_C] at hz'
    have hQz := (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hzne)
    simp [A,hQz]

/-- Instantiate the initial ratio construction for the integral minimal
    polynomial of a Pisot unit, retaining any non-Pisot conjugate zero. -/
theorem pisot_initial {q : ℝ} (h : OMA.S_arxiv_2010_01511.IsPisot q)
    (hs : ‖((minpoly ℤ q).coeff 0:ℂ)‖=1) :
    let P := (minpoly ℤ q).map (algebraMap ℤ ℂ)
    ∃ A B : ℂ[X],
      DiskSchur (fun z => A.eval z / B.eval z) ∧
      (∀ z : ℂ, ‖z‖<1 → B.eval z≠0) ∧
      (∀ n, (starRingEnd ℂ) (A.coeff n)=A.coeff n) ∧
      (∀ n, (starRingEnd ℂ) (B.coeff n)=B.coeff n) ∧
      (1-C ((1/q:ℝ):ℂ)*X)*A*P.reverse =
        (C ((1/q:ℝ):ℂ)-X)*(C (P.coeff 0)*P)*B ∧
      (∀ z : ℂ, z ≠ (q:ℂ) → Polynomial.aeval z (minpoly ℚ q)=0 → A.eval z=0) := by
  let P := (minpoly ℤ q).map (algebraMap ℤ ℂ)
  change ∃ A B : ℂ[X], _
  have hint : IsIntegral ℚ q := h.2.1.tower_top
  have he : (minpoly ℚ q).map (algebraMap ℚ ℂ) = P := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.2.1,Polynomial.map_map]
    rfl
  have hmonic : P.Monic := (minpoly.monic h.2.1).map _
  have hreal : P.map (starRingEnd ℂ)=P := by
    ext n
    simp [P,coeff_map]
  have hroot : P.IsRoot (q:ℂ) := by
    rw [← he]
    change ((minpoly ℚ q).map (algebraMap ℚ ℂ)).eval (q:ℂ)=0
    rw [← eval₂_eq_eval_map]
    change Polynomial.aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) q) _ =0
    rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  have hnodup : P.roots.Nodup := by
    rw [← he]
    exact Polynomial.nodup_roots (PerfectField.separable_of_irreducible (minpoly.irreducible hint)).map
  have hsmall : ∀ z, P.IsRoot z → z ≠ (q:ℂ) → ‖z‖<1 := by
    intro z hz hzne
    apply h.2.2 z _ hzne
    have hh := hz.eq_zero
    rwa [← he,← eval₂_eq_eval_map] at hh
  have hs' : ‖P.coeff 0‖=1 := by simpa [P,coeff_map] using hs
  obtain ⟨A,B,hsch,hB,hAr,hBr,hcross,hzero⟩ :=
    initial_ratio P q h.1 hmonic hreal hroot hnodup hsmall hs'
  refine ⟨A,B,hsch,hB,hAr,hBr,hcross,?_⟩
  intro z hzne hz
  apply hzero z hzne
  change P.eval z=0
  rw [← he,← eval₂_eq_eval_map]
  exact hz

end SchurPisot
#print axioms SchurPisot.pisot_initial
#print axioms SchurPisot.initial_ratio
