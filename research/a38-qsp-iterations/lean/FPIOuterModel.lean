module
public import FPISchur
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

/-- Literal complex complementary coordinate of the physical QSP sequence. -/
def physState (α θ:ℝ) : A38.Coord :=
  A38.state 3 θ (A38.extend ((1/2:ℝ) • phase (root α)))
def complement (α θ:ℝ) : ℂ :=
  ((physState α θ).a:ℂ)+Complex.I*((physState α θ).c:ℂ)

def zAt (θ:ℝ) : ℂ := (Real.cos (2*θ):ℂ)+Complex.I*(Real.sin (2*θ):ℂ)
def zbarAt (θ:ℝ) : ℂ := (Real.cos (2*θ):ℂ)-Complex.I*(Real.sin (2*θ):ℂ)

theorem zAt_mul_zbar (θ:ℝ) : zAt θ*zbarAt θ=1 := by
  apply Complex.ext
  · simp only [zAt,zbarAt,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq (2*θ)]
  · simp only [zAt,zbarAt,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
    ring

theorem zbar_norm (θ:ℝ) : ‖zbarAt θ‖=1 := by
  have h:‖zbarAt θ‖^2=1:=by
    rw [←Complex.normSq_eq_norm_sq]
    simp only [zbarAt,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq (2*θ)]
  nlinarith [norm_nonneg (zbarAt θ)]

private def wc (t s:ℝ) (v:A38.Coord) : A38.Coord :=
  ⟨t*v.a-s*v.c,v.b,s*v.a+t*v.c⟩
private def zc (C S:ℝ) (v:A38.Coord) : A38.Coord :=
  ⟨C*v.a-S*v.b,S*v.a+C*v.b,v.c⟩
private def pathCoord (C S t h:ℝ) : A38.Coord :=
  zc (C^2-S^2) (2*S*C) (wc t h
    (zc (C^2-S^2) (2*S*C) (wc t h
      (zc (C^2-S^2) (-2*S*C) (wc t h ⟨C,S,0⟩)))))

private def compRaw (C S:ℝ) (z zb:ℂ) : ℂ :=
  ((C^7:ℝ):ℂ)*z^3+((2*S^2*C^5:ℝ):ℂ)*z^2-((S^2*C^5+2*S^4*C^3:ℝ):ℂ)*z+
  ((4*S^4*C^3:ℝ):ℂ)+((S^2*C^5-3*S^4*C^3-3*S^6*C:ℝ):ℂ)*zb-
  ((2*S^2*C^5+4*S^4*C^3:ℝ):ℂ)*zb^2-((S^2*C^5:ℝ):ℂ)*zb^3

private theorem comp_algebra (C S t h:ℝ) (hQ:S^2+C^2=1) (hT:h^2+t^2=1) :
    ((pathCoord C S t h).a:ℂ)+Complex.I*((pathCoord C S t h).c:ℂ)=
      compRaw C S ((t:ℂ)+Complex.I*(h:ℂ)) ((t:ℂ)-Complex.I*(h:ℂ)) := by
  apply Complex.ext
  · simp only [pathCoord,wc,zc,compRaw,pow_succ,pow_zero,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.one_re,Complex.one_im]
    linear_combination
      (C*(3*C^6*t-3*C^4*S^2*t-2*C^4*t-4*C^2*S^4+4*C^2*S^2*t+
        2*C^2*S^2-C^2*t-2*S^4*t+2*S^4+S^2*t))*hT+
      (-C*(t-1)*(t+1)*(3*C^4*t-4*C^2*S^2*t-2*C^2*S^2+C^2*t+
        S^4*t-2*S^4-S^2*t))*hQ
  · simp only [pathCoord,wc,zc,compRaw,pow_succ,pow_zero,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.one_re,Complex.one_im]
    linear_combination
      (C*h*(C^6+C^4*S^2-C^2+S^2))*hT+
      (-C*h*(4*C^4*t^2-C^4+8*C^2*S^2*t-2*C^2*S^2+3*C^2*t^2-C^2+
        3*S^4-S^2*t^2+2*S^2*t+S^2+t^2))*hQ

private theorem physState_path (α θ:ℝ) :
    physState α θ=pathCoord (Real.cos α) (Real.sin α) (Real.cos (2*θ)) (Real.sin (2*θ)) := by
  unfold physState
  simp only [A38.state,A38.pushW,A38.pushZ,Nat.reduceAdd,twice_phase_0,twice_phase_1,
    twice_phase_2,twice_phase_3,root,state3,Matrix.cons_val]
  have hcos:Real.cos (2*α)=Real.cos α^2-Real.sin α^2:=by
    rw [cos_double]
    nlinarith [Real.sin_sq_add_cos_sq α]
  rw [show 3*α-2*α=α by ring,Real.sin_neg,Real.cos_neg,Real.sin_two_mul α,hcos]
  simp only [pathCoord,wc,zc]
  congr 1 <;> ring

private def scaledP (C S:ℝ) (z:ℂ) : ℂ :=
  ((C^7:ℝ):ℂ)+((2*S^2*C^5:ℝ):ℂ)*z-
  ((S^2*C^5+2*S^4*C^3:ℝ):ℂ)*z^2+((4*S^4*C^3:ℝ):ℂ)*z^3+
  ((S^2*C^5-3*S^4*C^3-3*S^6*C:ℝ):ℂ)*z^4-
  ((2*S^2*C^5+4*S^4*C^3:ℝ):ℂ)*z^5-((S^2*C^5:ℝ):ℂ)*z^6

private theorem scaledP_eq (C S:ℝ) (hC:C≠0) (z:ℂ) :
    ((C:ℂ)^7)*P6 ((S/C)^2) z=scaledP C S z := by
  unfold P6 scaledP
  push_cast
  have hC':(C:ℂ)≠0:=by exact_mod_cast hC
  field_simp [hC'] <;> ring

private theorem Laurent_raw (C S:ℝ) (z zb:ℂ) (hz:z*zb=1) :
    z^3*scaledP C S zb=compRaw C S z zb := by
  have h1:z^3*zb=z^2:=by linear_combination z^2*hz
  have h2:z^3*zb^2=z:=by linear_combination (z^2*zb+z)*hz
  have h3:z^3*zb^3=1:=by linear_combination (z^2*zb^2+z*zb+1)*hz
  have h4:z^3*zb^4=zb:=by linear_combination zb*h3
  have h5:z^3*zb^5=zb^2:=by linear_combination zb^2*h3
  have h6:z^3*zb^6=zb^3:=by linear_combination zb^3*h3
  unfold scaledP compRaw
  linear_combination
    ((2*S^2*C^5:ℝ):ℂ)*h1-((S^2*C^5+2*S^4*C^3:ℝ):ℂ)*h2+
    ((4*S^4*C^3:ℝ):ℂ)*h3+
    ((S^2*C^5-3*S^4*C^3-3*S^6*C:ℝ):ℂ)*h4-
    ((2*S^2*C^5+4*S^4*C^3:ℝ):ℂ)*h5-((S^2*C^5:ℝ):ℂ)*h6

/-- The actual complementary spectral factor, including the leading positive
normalization, is the explicit finite closed-disk zero-free polynomial. -/
theorem complement_factor (α θ:ℝ) (hC:Real.cos α≠0) :
    complement α θ=(zAt θ)^3*((Real.cos α:ℂ)^7*
      P6 ((Real.sin α/Real.cos α)^2) (zbarAt θ)) := by
  unfold complement
  rw [physState_path,scaledP_eq _ _ hC,Laurent_raw _ _ _ _ (zAt_mul_zbar θ)]
  exact comp_algebra _ _ _ _ (Real.sin_sq_add_cos_sq α) (Real.sin_sq_add_cos_sq (2*θ))

theorem path_cos_pos (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) : 0<Real.cos α := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

theorem path_x_lt (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    (Real.sin α/Real.cos α)^2<1/3 := by
  have hc:=path_cos_pos α h0 hα
  have ht:1/2<Real.cos (2*α):=by
    rw [←Real.cos_pi_div_three]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  rw [cos_double] at ht
  rw [div_pow,div_lt_iff₀ (by positivity:0<Real.cos α^2)]
  nlinarith [Real.sin_sq_add_cos_sq α]

theorem path_outer (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    0<Real.cos α^7 ∧ ∀ z:ℂ,‖z‖≤1→P6 ((Real.sin α/Real.cos α)^2) z≠0 := by
  refine ⟨pow_pos (path_cos_pos α h0 hα) _,?_⟩
  intro z hz
  exact (P6_good _ (sq_nonneg _) (path_x_lt α h0 hα) z hz).1

theorem complement_ne_zero (α θ:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    complement α θ≠0 := by
  have hc:=path_cos_pos α h0 hα
  rw [complement_factor _ _ hc.ne']
  have hz:zAt θ≠0:=by
    intro h;have hh:=zAt_mul_zbar θ;rw [h,zero_mul] at hh;norm_num at hh
  exact mul_ne_zero (pow_ne_zero _ hz)
    (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hc.ne'))
      ((path_outer α h0 hα).2 _ (le_of_eq (zbar_norm θ))))

theorem path_response_strict (α θ:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    |A38.response 3 θ (A38.extend ((1/2:ℝ) • phase (root α)))|<1 := by
  have hnorm:=A38.state_norm 3 θ (A38.extend ((1/2:ℝ) • phase (root α)))
  change (physState α θ).a^2+(physState α θ).b^2+(physState α θ).c^2=1 at hnorm
  have hpos:0<(physState α θ).a^2+(physState α θ).c^2:=by
    by_contra! h
    have ha:(physState α θ).a=0:=by nlinarith [sq_nonneg (physState α θ).c]
    have hc:(physState α θ).c=0:=by nlinarith [sq_nonneg (physState α θ).a]
    exact complement_ne_zero α θ h0 hα (by simp [complement,ha,hc])
  rw [A38.response_state,abs_lt]
  change -(1:ℝ)<(physState α θ).b ∧ (physState α θ).b<1
  constructor <;> nlinarith

theorem target_strict (α:ℝ) (h0:0≤α) (hα:α<Real.pi/6) :
    ∀ x∈Set.Icc (-1:ℝ) 1,|(A38.targetPoly 3 (target α)).eval x|<1 := by
  intro x hx
  let θ:=Real.arccos x
  have hc:Real.cos θ=x:=Real.cos_arccos hx.1 hx.2
  rw [←hc,A38.targetPoly_eval_cos,target,actualCoeff,A38.coeffMap_response]
  exact path_response_strict α θ h0 hα

theorem target_degree_six (α:ℝ) (h0:0<α) (hα:α<Real.pi/6) :
    (A38.targetPoly 3 (target α)).natDegree=6 := by
  have hb:0<b α:=by
    rw [b_formula]
    exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])))
      (pow_pos (path_cos_pos α h0.le hα) _)
  have hh:(target α) (Fin.last 3)≠0:=by
    rw [target_formula]
    exact hb.ne'
  exact A38.targetPoly_degree 3 _ hh

#print axioms complement_factor
#print axioms path_outer
#print axioms target_strict
end
end A38FPI
