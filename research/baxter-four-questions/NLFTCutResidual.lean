module
public import NLFTCutAlgebra
public import NLFTOuterCanonical
public import NLFTWienerNeumann
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The exact Wiener realization of the approximate Riemann-Hilbert identity,
derived from actual finite transfer products, not an assumed inverse relation. -/
def cutU (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):Wiener :=
  wreflect (wEmb (leftCut F n J).a)*wreflect (canonicalInverse b)
def cutError (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):Wiener :=
  wEmb (leftCut F n J).b-wproject (fun k=>k≤n) (b*cutU F b n J)
def cutDelta (F:FourierL2)(b:Wiener)(J:ℕ):ℝ :=
  norm2W (wEmb (bilateralPair F J).a-canonicalOuter b)+
  norm2W (wEmb (bilateralPair F J).b-b)
def cutAError (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):Wiener :=
  wreflect (wEmb (leftCut F n J).a)*(wEmb (bilateralPair F J).a-canonicalOuter b)+
  wEmb (leftCut F n J).b*wreflect (wEmb (bilateralPair F J).b-b)
def cutBError (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):Wiener :=
  wreflect (wEmb (leftCut F n J).a)*(wEmb (bilateralPair F J).b-b)-
  wEmb (leftCut F n J).b*wreflect (wEmb (bilateralPair F J).a-canonicalOuter b)

lemma cutDelta_nonneg (F:FourierL2)(b:Wiener)(J:ℕ):0≤cutDelta F b J :=
  add_nonneg (norm2W_nonneg _) (norm2W_nonneg _)

lemma canonical_reflect_inverse (b:Wiener):
    wreflect (canonicalOuter b)*wreflect (canonicalInverse b)=1 := by
  have h:=congrArg (fun x:Wiener=>wreflect x) (canonical_inverse b)
  rwa [wreflect_mul,wreflect_one] at h

lemma cutU_recover (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):
    cutU F b n J*wreflect (canonicalOuter b)=wreflect (wEmb (leftCut F n J).a) := by
  unfold cutU
  rw [mul_assoc,mul_comm (wreflect (canonicalInverse b)),canonical_reflect_inverse,mul_one]

lemma cutU_support (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):
    WSupport (cutU F b n J) (fun k=>0≤k) := by
  unfold cutU
  exact wSupport_mul
    (wSupport_weaken (wSupport_reflect (leftCut_wa_support F n J)) (fun k hk=>by omega))
    (wSupport_weaken (wSupport_reflect (canonicalInverse_support b)) (fun k hk=>by omega))
    (fun i j hi hj=>by omega)

lemma cutAError_bound (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):
    norm2W (cutAError F b n J)≤cutDelta F b J := by
  have h:=leftCut_circle_bounds F n J
  unfold cutAError cutDelta
  rw [wreflect_emb]
  refine (norm2W_add _ _).trans ?_
  have h1:=norm2W_mul_circle_finite (reflect (leftCut F n J).a)
    (wEmb (bilateralPair F J).a-canonicalOuter b) 1 h.2.2.1
  have h2:=norm2W_mul_circle_finite (leftCut F n J).b
    (wreflect (wEmb (bilateralPair F J).b-b)) 1 h.2.1
  rw [one_mul] at h1
  rw [one_mul,norm2W_reflect] at h2
  exact add_le_add h1 h2

lemma cutBError_bound (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ):
    norm2W (cutBError F b n J)≤cutDelta F b J := by
  have h:=leftCut_circle_bounds F n J
  unfold cutBError cutDelta
  rw [wreflect_emb]
  refine (norm2W_sub _ _).trans ?_
  have h1:=norm2W_mul_circle_finite (reflect (leftCut F n J).a)
    (wEmb (bilateralPair F J).b-b) 1 h.2.2.1
  have h2:=norm2W_mul_circle_finite (leftCut F n J).b
    (wreflect (wEmb (bilateralPair F J).a-canonicalOuter b)) 1 h.2.1
  rw [one_mul] at h1
  rw [one_mul,norm2W_reflect] at h2
  linarith

/-- The left-cut off-diagonal is the true projection of b*u, up to an
explicit error controlled by convergence of the full product. -/
theorem cutError_identity (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ)(h:n.natAbs≤J):
    cutError F b n J=wproject (fun k=>k≤n)
      (cutBError F b n J*wreflect (canonicalInverse b)) := by
  let v:=wreflect (canonicalInverse b)
  let l:=wreflect (wEmb (leftCut F n J).a)
  let H:=wEmb (leftCut F n J).b
  let bj:=wEmb (bilateralPair F J).b
  let aj:=wEmb (bilateralPair F J).a
  have hv:wreflect (canonicalOuter b)*v=1:=canonical_reflect_inverse b
  have hrel:wEmb (rightCut F n J).b*v=
      b*cutU F b n J-H+cutBError F b n J*v := by
    rw [rightCut_w_b_identity F n J h]
    change (l*bj-H*wreflect aj)*v=b*(l*v)-H+
      (l*(bj-b)-H*wreflect (aj-canonicalOuter b))*v
    rw [wreflect_sub]
    linear_combination -H * hv
  have hs:WSupport v (fun k=>0≤k):=
    wSupport_weaken (wSupport_reflect (canonicalInverse_support b)) (fun k hk=>by omega)
  have he:=congrArg (fun p:Wiener=>wproject (fun k=>k≤n) p) hrel
  rw [rightCut_b_mul_project_zero F n J v hs,map_add,map_sub,
    leftCut_b_project F n J h] at he
  unfold cutError
  linear_combination he

theorem cutError_bound (F:FourierL2)(b:Wiener)(n:ℤ)(J:ℕ)(h:n.natAbs≤J):
    norm2W (cutError F b n J)≤‖canonicalInverse b‖*cutDelta F b J := by
  rw [cutError_identity F b n J h]
  refine (norm2W_project _ _).trans ?_
  rw [mul_comm]
  exact (norm2W_mul_le _ _).trans (by rw [wnorm_reflect];gcongr;exact cutBError_bound F b n J)

lemma cutA_identity (F:FourierL2)(b:Wiener)(hb:‖b‖<1)(n:ℤ)(J:ℕ)(h:n.natAbs≤J):
    wEmb (rightCut F n J).a=
      cutU F b n J-wreflect b*wproject (fun k=>n<k) (b*cutU F b n J)+
      wreflect b*cutError F b n J+cutAError F b n J := by
  let u:=cutU F b n J
  let l:=wreflect (wEmb (leftCut F n J).a)
  let H:=wEmb (leftCut F n J).b
  have hl:l=u*wreflect (canonicalOuter b):=(cutU_recover F b n J).symm
  have hp:wproject (fun k=>k≤n) (b*u)+wproject (fun k=>n<k) (b*u)=b*u:=by
    apply wcoef_ext
    intro k
    rw [wcoef_add,wcoef_project,wcoef_project]
    by_cases hk:k≤n
    · rw [ite_eq_left hk,ite_eq_right (by omega),add_zero]
    · rw [ite_eq_right hk,ite_eq_left (by omega),zero_add]
  rw [rightCut_w_a_identity F n J h]
  change l*wEmb (bilateralPair F J).a+H*wreflect (wEmb (bilateralPair F J).b)=
    u-wreflect b*wproject (fun k=>n<k) (b*u)+wreflect b*cutError F b n J+cutAError F b n J
  unfold cutError cutAError
  change l*wEmb (bilateralPair F J).a+H*wreflect (wEmb (bilateralPair F J).b)=
    u-wreflect b*wproject (fun k=>n<k) (b*u)+wreflect b*(H-wproject (fun k=>k≤n) (b*u))+
      (l*(wEmb (bilateralPair F J).a-canonicalOuter b)+H*wreflect (wEmb (bilateralPair F J).b-b))
  rw [wreflect_sub,hl]
  have hd:=canonical_det b hb
  have hd':wreflect (canonicalOuter b)*canonicalOuter b=1-b*wreflect b:=by rw [mul_comm];exact hd
  linear_combination u*hd' + wreflect b*hp

/-- Actual Riemann-Hilbert residual in L², with no assumption of convergence
of either of the two cuts individually. -/
theorem cut_residual_bound (F:FourierL2)(b:Wiener)(hb:‖b‖<1)(n:ℤ)(J:ℕ)(h:n.natAbs≤J):
    norm2W (cutU F b n J-wscalar (rightNormalizer F n J:ℂ)-wK b n (cutU F b n J))
      ≤ (1+‖b‖*‖canonicalInverse b‖)*cutDelta F b J := by
  let u:=cutU F b n J
  let c:ℂ:=(rightNormalizer F n J:ℂ)
  let e:=cutError F b n J
  let E:=cutAError F b n J
  have hu:wproject (fun k=>0≤k) u=u:=wproject_eq_self (cutU_support F b n J)
  have he:=congrArg (fun p:Wiener=>wproject (fun k=>0≤k) p) (cutA_identity F b hb n J h)
  rw [rightCut_a_nonneg_projection,map_add,map_add,map_sub,hu] at he
  change wscalar c=u-wK b n u+wproject (fun k=>0≤k) (wreflect b*e)+
    wproject (fun k=>0≤k) E at he
  have hres:u-wscalar c-wK b n u=
      -(wproject (fun k=>0≤k) (wreflect b*e)+wproject (fun k=>0≤k) E):=by
    linear_combination -he
  change norm2W (u-wscalar c-wK b n u)≤_
  rw [hres,norm2W_neg]
  have h1: norm2W (wproject (fun k=>0≤k) (wreflect b*e))≤‖b‖*norm2W e:=by
    refine (norm2W_project _ _).trans ?_
    rw [←wnorm_reflect b]
    exact norm2W_mul_le _ _
  have h2:norm2W (wproject (fun k=>0≤k) E)≤cutDelta F b J:=
    (norm2W_project _ _).trans (cutAError_bound F b n J)
  have h3:=mul_le_mul_of_nonneg_left (cutError_bound F b n J h) (norm_nonneg b)
  exact (norm2W_add _ _).trans (by linarith)

/-- The coefficient residual has a genuine L² error; the threshold estimate
does not require l¹ convergence of the finite truncations themselves. -/
theorem cut_coeff_bound (F:FourierL2)(b:Wiener)(hb:‖b‖<1)(n:ℤ)(J:ℕ)(h:n.natAbs≤J):
    leftNormalizer F n J*‖F n‖≤
      ‖wcoef (b*wNeumann b n) n‖+
      (‖canonicalInverse b‖+‖b‖*((1+‖b‖*‖canonicalInverse b‖)/(1-‖b‖^2)))*
      cutDelta F b J := by
  let u:=cutU F b n J
  let c:ℂ:=(rightNormalizer F n J:ℂ)
  let v:=wNeumann b n
  let e:=cutError F b n J
  let K:ℝ:=(1+‖b‖*‖canonicalInverse b‖)/(1-‖b‖^2)
  have hd:0<1-‖b‖^2:=by nlinarith [norm_nonneg b]
  have hU:norm2W (u-c • v)≤K*cutDelta F b J:=by
    refine (norm2W_resolvent_diff b n hb c u).trans ?_
    have hR:=cut_residual_bound F b hb n J h
    change norm2W (u-wscalar c-wK b n u)≤_ at hR
    dsimp [K]
    rw [div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hd).mpr hR
  have hce:norm2W e≤‖canonicalInverse b‖*cutDelta F b J:=cutError_bound F b n J h
  have hcd:‖c‖≤1:=by
    dsimp [c]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rightNormalizer_bounds F n J).1]
    exact (rightNormalizer_bounds F n J).2
  have hcoeff:wcoef (wEmb (leftCut F n J).b) n=
      c*wcoef (b*v) n+wcoef (b*(u-c • v)) n+wcoef e n:=by
    have he:=congrArg (fun p:Wiener=>wcoef p n) (show e=wEmb (leftCut F n J).b-
      wproject (fun k=>k≤n) (b*u) from rfl)
    rw [wcoef_sub,wcoef_project,ite_eq_left (le_refl n)] at he
    rw [mul_sub,mul_smul_comm,wcoef_sub,wcoef_smul]
    linear_combination -he
  have hvec:=norm2W_coeff (b*(u-c • v)) n
  have hvec':‖wcoef (b*(u-c • v)) n‖≤‖b‖*(K*cutDelta F b J):=
    hvec.trans ((norm2W_mul_le _ _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg b)))
  have he':‖wcoef e n‖≤‖canonicalInverse b‖*cutDelta F b J:=
    (norm2W_coeff _ _).trans hce
  have hh:=norm_add_le (c*wcoef (b*v) n+wcoef (b*(u-c • v)) n) (wcoef e n)
  rw [←hcoeff,wcoef_emb,leftCut_last_coef F n J h,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (leftNormalizer_bounds F n J).1] at hh
  have ht:=norm_add_le (c*wcoef (b*v) n) (wcoef (b*(u-c • v)) n)
  rw [norm_mul] at ht
  have hc:‖c‖*‖wcoef (b*v) n‖≤‖wcoef (b*v) n‖:=
    mul_le_of_le_one_left (norm_nonneg _) hcd
  change leftNormalizer F n J*‖F n‖≤_
  dsimp [K,v] at *
  linarith

#print axioms cutError_identity
#print axioms cutA_identity
#print axioms cut_residual_bound
#print axioms cut_coeff_bound
end BaxterNLFT
end

