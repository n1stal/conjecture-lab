module
public import BaxterEchoBounds

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def echoShift (r L:ℕ):ℤ:= -((packetLen r:ℤ)+(L:ℤ)*(period r:ℤ))
def echoLeft (r:ℕ)(M:ℝ)(L:ℕ):List (ℤ × ℂ):=
  shiftList (echoShift r L) (intervalList (packetF r M) 0 (packetLen r))
def echoPotential (r:ℕ)(M θ:ℝ)(L:ℕ):List (ℤ × ℂ):=
  (echoLeft r M L++centralList (period r) θ L)++mirrorList (echoLeft r M L)
def echoTransform (r:ℕ)(M θ:ℝ)(L:ℕ):LoopPair :=
  finiteProduct .compact (echoPotential r M θ L)
def shiftedPacket (r:ℕ)(M:ℝ)(L:ℕ):LoopPair:=shiftPair (echoShift r L) (packetPair r M)
def shiftedLinear (r:ℕ)(M:ℝ)(L:ℕ):Laurent:=shift (echoShift r L) (packetLinear r M)
def shiftError (r:ℕ)(M:ℝ)(L:ℕ):ℝ:=(L:ℝ)*(2*packetAmp r M*(period r:ℝ))

lemma echoLeft_actual (r:ℕ)(M:ℝ)(L:ℕ):
    finiteProduct .compact (echoLeft r M L)=shiftedPacket r M L := by
  unfold echoLeft shiftedPacket
  rw [shifted_product]
  rfl

theorem echo_actual (r:ℕ)(M θ:ℝ)(L:ℕ):
    echoTransform r M θ L=
      echoPair (shiftedPacket r M L) (centralPair (period r) θ L) := by
  unfold echoTransform echoPotential echoPair
  rw [finiteProduct_append,finiteProduct_append,mirrored_product,echoLeft_actual]
  rfl

lemma echoLeft_index (r:ℕ)(M:ℝ)(L:ℕ)(x:ℤ × ℂ)(hx:x∈echoLeft r M L):
    x.1< -((L:ℤ)*(period r:ℤ)) := by
  obtain ⟨y,hy,he,_⟩:=mem_shiftList _ _ _ hx
  have hh:=mem_interval (packetF r M) 0 (packetLen r) y hy
  dsimp [echoShift] at he
  omega

lemma echoRight_index (r:ℕ)(M:ℝ)(L:ℕ)(x:ℤ × ℂ)(hx:x∈mirrorList (echoLeft r M L)):
    (L:ℤ)*(period r:ℤ)<x.1 := by
  obtain ⟨y,hy,he,_⟩:=mem_mirrorList _ _ hx
  have hh:=echoLeft_index r M L y hy
  omega

lemma central_index (r:ℕ)(θ:ℝ)(L:ℕ)(x:ℤ × ℂ)(hx:x∈centralList (period r) θ L):
    0≤x.1 ∧ x.1<(L:ℤ)*(period r:ℤ) := by
  obtain ⟨j,hj,he,_⟩:=central_mem _ _ _ _ hx
  rw [he]
  exact ⟨by positivity,mul_lt_mul_of_pos_right (by exact_mod_cast hj) (by exact_mod_cast period_pos r)⟩

/-- The three blocks are genuine disjoint native time intervals,
not rearranged transfer factors. -/
theorem echo_order (r:ℕ)(M θ:ℝ)(L:ℕ):OrderedL (echoPotential r M θ L) := by
  have hl:OrderedL (echoLeft r M L):=
    shiftList_order _ _ (ordered_interval _ _ _)
  have hc:OrderedL (centralList (period r) θ L):=centralList_order _ (period_pos r) _ _
  have hr:=mirrorList_order _ hl
  have hmid:OrderedL (echoLeft r M L++centralList (period r) θ L):=by
    apply ordered_append _ _ hl hc
    intro x hx y hy
    have h1:=echoLeft_index r M L x hx
    have h2:=central_index r θ L y hy
    have hz:0≤(L:ℤ)*(period r:ℤ):=by positivity
    omega
  unfold echoPotential
  apply ordered_append _ _ hmid hr
  · intro x hx y hy
    have h2:=echoRight_index r M L y hy
    rcases List.mem_append.mp hx with hl'|hc'
    · have h1:=echoLeft_index r M L x hl'
      have hz:0≤(L:ℤ)*(period r:ℤ):=by positivity
      omega
    · have h1:=central_index r θ L x hc'
      omega

theorem echo_mass (r:ℕ)(M θ:ℝ)(L:ℕ)(hM:0≤M):
    2*M≤listMass (echoPotential r M θ L) := by
  have hl:listMass (echoLeft r M L)=M := by
    unfold echoLeft
    rw [shiftList_mass,listMass_interval,packetMass r M hM]
  unfold echoPotential
  rw [listMass_append,listMass_append,mirrorList_mass,hl]
  linarith [listMass_nonneg (centralList (period r) θ L)]

lemma echoLeft_amplitude (r:ℕ)(M:ℝ)(L:ℕ)(hM:0≤M)(x:ℤ × ℂ)(hx:x∈echoLeft r M L):
    ‖x.2‖=packetAmp r M := by
  obtain ⟨y,hy,_,he⟩:=mem_shiftList _ _ _ hx
  have hh:=mem_interval (packetF r M) 0 (packetLen r) y hy
  rw [he,hh.2.2,packetF_norm r M hM]

theorem echo_peak (r:ℕ)(M θ:ℝ)(L:ℕ)(hM:0≤M)(hθ:0≤θ)(hθ':θ<Real.pi/2)
    (cap:ℝ)(hp:packetAmp r M<cap)(hc:Real.tan θ<cap):
    ∀x∈echoPotential r M θ L,‖x.2‖<cap := by
  intro x hx
  unfold echoPotential at hx
  rcases List.mem_append.mp hx with h|h
  · rcases List.mem_append.mp h with h|h
    · rw [echoLeft_amplitude r M L hM x h]
      exact hp
    · obtain ⟨j,hj,_,he⟩:=central_mem _ _ _ _ h
      rw [he,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ hθ'.le)]
      exact hc
  · obtain ⟨y,hy,_,he⟩:=mem_mirrorList _ _ h
    rw [he,norm_neg,norm_star,echoLeft_amplitude r M L hM y hy]
    exact hp

theorem shiftedPacket_det (r:ℕ)(M:ℝ)(L:ℕ):pairDet .compact (shiftedPacket r M L)=1 := by
  rw [←echoLeft_actual]
  exact finiteProduct_det _ _ (fun x hx=>admissible_compact _)

theorem shiftedPacket_approx (r:ℕ)(M:ℝ)(L:ℕ)(hM:0≤M):
    Wnorm ((shiftedPacket r M L).a-1)+
      Wnorm ((shiftedPacket r M L).b-shiftedLinear r M L)≤packetErr r M := by
  change Wnorm ((packetPair r M).a-1)+
    Wnorm (shift (echoShift r L) (packetPair r M).b-shift (echoShift r L) (packetLinear r M))≤_
  rw [←shift_sub_poly,Wnorm_shift]
  exact packet_approx r M hM

theorem shiftedLinear_norm (r:ℕ)(M:ℝ)(L:ℕ)(hM:0≤M):Wnorm (shiftedLinear r M L)≤M := by
  unfold shiftedLinear
  rw [Wnorm_shift]
  exact packetLin_norm r M hM

theorem shiftedLinear_pal (r:ℕ)(M:ℝ)(L:ℕ):
    reflect (shiftedLinear r M L)=
      shift (-((packetLen r:ℤ)-1)-2*echoShift r L) (shiftedLinear r M L) := by
  exact shifted_palindrome _ _ _ (packetLin_reflect r M)

theorem shiftedLinear_period (r:ℕ)(M:ℝ)(L:ℕ)(hM:0≤M)(j:ℤ)(hj:j.natAbs≤L):
    Wnorm (shift (j*(period r:ℤ)) (shiftedLinear r M L)-shiftedLinear r M L)≤shiftError r M L := by
  unfold shiftedLinear
  rw [shifted_difference_norm]
  refine (packetLin_shift_bound r M hM j).trans ?_
  unfold shiftError
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj)
    (by have :=packetAmp_nonneg r M hM;positivity)

def centralBound:ℝ:=Real.exp (Real.pi/2)

lemma centralBound_pos:0<centralBound:=Real.exp_pos _

lemma error_nonneg (r:ℕ)(M:ℝ)(hM:0≤M)(L:ℕ):0≤packetErr r M ∧ 0≤shiftError r M L := by
  have :=packetAmp_nonneg r M hM
  constructor
  · unfold packetErr;positivity
  · unfold shiftError;positivity

/-- Complete genuine finite echo data estimate at native input parameters. -/
theorem echo_actual_errors (r L:ℕ)(M θ:ℝ)(hM:1≤M)
    (hθ:0≤θ)(hθ':θ<Real.pi/2)(htotal:(L:ℝ)*θ≤Real.pi/2)
    (hE:packetErr r M≤1):
    Wnorm ((echoTransform r M θ L).a-(centralPair (period r) θ L).a)≤
      diagError centralBound M (packetErr r M) (shiftError r M L) ∧
    Wnorm ((echoTransform r M θ L).b-(centralPair (period r) θ L).b)≤
      offError centralBound M (packetErr r M) (shiftError r M L) (Real.cos ((L:ℝ)*θ)) := by
  have hM0:0≤M:=by linarith
  have ⟨he,hs⟩:=error_nonneg r M hM0 L
  have hτ:0≤Real.cos ((L:ℝ)*θ):=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos,mul_nonneg (by positivity : 0≤(L:ℝ)) hθ],htotal⟩
  have HG:pairNorm (centralPair (period r) θ L)≤centralBound :=
    (central_norm_bound _ _ hθ hθ' _).trans (Real.exp_le_exp.mpr htotal)
  have ⟨ha,hb⟩:=central_grid (period r) θ hθ hθ' L
  have ⟨hva,hvb⟩:=central_value_one (period r) θ hθ hθ' L
  rw [echo_actual]
  exact echo_error (shiftedPacket r M L) (centralPair (period r) θ L) (shiftedLinear r M L)
    _ (period r) L centralBound M (packetErr r M) (shiftError r M L) _ _
    centralBound_pos.le hM he hE hs hτ (shiftedPacket_det _ _ _) (shiftedLinear_norm _ _ _ hM0)
    (shiftedLinear_pal _ _ _) (shiftedPacket_approx _ _ _ hM0)
    (fun j hj=>shiftedLinear_period r M L hM0 j hj) HG ha hb hva hvb

/-- Actual zero-free normalized exterior polynomial from the echo:
positive real part is proved throughout the analytic closed disk. -/
theorem echo_outer (r L:ℕ)(M θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)
    (htotal:(L:ℝ)*θ≤Real.pi/2)(η:ℝ)
    (hη:η<Real.cos ((L:ℝ)*θ))
    (herr:Wnorm ((echoTransform r M θ L).a-(centralPair (period r) θ L).a)≤η):
    FiniteOuter (echoTransform r M θ L).a := by
  let P:=echoTransform r M θ L
  let G:=centralPair (period r) θ L
  have ho:=echo_order r M θ L
  have hS:HasSupport P.a (fun j=>j≤0):=(finiteProduct_support .compact _ ho).1
  have hp0:∃ a0:ℝ,0<a0 ∧ coef P.a 0=(a0:ℂ) :=
    ⟨listNormalizer .compact _,listNormalizer_pos .compact _ (fun x hx=>admissible_compact _),
      finiteProduct_a0 .compact _ ho⟩
  apply positive_exterior_outer _ hS hp0
  intro w hw
  have hG:=central_re_lower (period r) θ hθ hθ' w hw L htotal
  change Real.cos ((L:ℝ)*θ)≤(antiEval G.a w).re at hG
  have H:‖antiEval (P.a-G.a) w‖≤η:=
    (antiEval_norm_le _ _ hw).trans herr
  rw [antiEval_sub] at H
  have hre:|(antiEval P.a w-antiEval G.a w).re|≤η:=(Complex.abs_re_le_norm _).trans H
  rw [Complex.sub_re] at hre
  have hr: -η≤(antiEval P.a w).re-(antiEval G.a w).re:=(abs_le.mp hre).1
  linarith

theorem echo_norm_final (r L:ℕ)(M θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)
    (htotal:(L:ℝ)*θ≤Real.pi/2)(e₁ e₂:ℝ)
    (h1:Wnorm ((echoTransform r M θ L).a-(centralPair (period r) θ L).a)≤e₁)
    (h2:Wnorm ((echoTransform r M θ L).b-(centralPair (period r) θ L).b)≤e₂):
    pairNorm (echoTransform r M θ L)≤centralBound+e₁+e₂ := by
  have h:=central_norm_bound (period r) θ hθ hθ' L
  have hc:pairNorm (centralPair (period r) θ L)≤centralBound:=h.trans (Real.exp_le_exp.mpr htotal)
  unfold pairNorm at hc ⊢
  linarith [Wnorm_from_difference (echoTransform r M θ L).a (centralPair (period r) θ L).a,
    Wnorm_from_difference (echoTransform r M θ L).b (centralPair (period r) θ L).b]

#print axioms echo_actual
#print axioms echo_order
#print axioms echo_mass
#print axioms echo_peak
#print axioms echo_actual_errors
#print axioms echo_outer
end BaxterNLFT
end
