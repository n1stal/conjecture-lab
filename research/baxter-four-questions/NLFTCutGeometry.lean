module
public import NLFTL2Limit
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators ENNReal Topology
open Filter Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Actual finite product of the native sites -J,...,n, inclusive. -/
def leftCut (F:FourierL2) (n:ℤ) (J:ℕ) : LoopPair :=
  block .compact (fun k=>F k) (-(J:ℤ)) (n+(J:ℤ)+1).toNat
/-- Actual finite product of the native sites n+1,...,J, inclusive. -/
def rightCut (F:FourierL2) (n:ℤ) (J:ℕ) : LoopPair :=
  block .compact (fun k=>F k) (n+1) ((J:ℤ)-n).toNat

def leftNormalizer (F:FourierL2) (n:ℤ) (J:ℕ) : ℝ :=
  normalizerProduct .compact (fun k=>F k) (-(J:ℤ)) (n+(J:ℤ)+1).toNat
def rightNormalizer (F:FourierL2) (n:ℤ) (J:ℕ) : ℝ :=
  normalizerProduct .compact (fun k=>F k) (n+1) ((J:ℤ)-n).toNat
def bilateralNormalizer (F:FourierL2) (J:ℕ) : ℝ :=
  normalizerProduct .compact (fun k=>F k) (-(J:ℤ)) (2*J+1)

private theorem cut_index (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    -(J:ℤ)≤n ∧ n≤(J:ℤ) := by
  have hh:(n.natAbs:ℤ)≤(J:ℤ):=by exact_mod_cast h
  rw [←Int.abs_eq_natAbs] at hh
  exact abs_le.mp hh

private theorem left_length_cast (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    ((n+(J:ℤ)+1).toNat:ℤ)=n+(J:ℤ)+1 := by
  have hi:-(J:ℤ)≤n:=(cut_index n J h).1
  exact Int.toNat_of_nonneg (by omega)
private theorem right_length_cast (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    (((J:ℤ)-n).toNat:ℤ)=(J:ℤ)-n := by
  have hi:n≤(J:ℤ):=(cut_index n J h).2
  exact Int.toNat_of_nonneg (by omega)
private theorem cut_length_sum (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    (n+(J:ℤ)+1).toNat+((J:ℤ)-n).toNat=2*J+1 := by
  have hL:=left_length_cast n J h
  have hR:=right_length_cast n J h
  omega

theorem bilateral_cut (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    bilateralPair F J=pairMul .compact (leftCut F n J) (rightCut F n J) := by
  unfold bilateralPair leftCut rightCut
  rw [←cut_length_sum n J h,block_add]
  rw [left_length_cast n J h,show -(J:ℤ)+(n+(J:ℤ)+1)=n+1 by ring]

theorem bilateral_normalizer_cut (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    bilateralNormalizer F J=leftNormalizer F n J*rightNormalizer F n J := by
  unfold bilateralNormalizer leftNormalizer rightNormalizer
  rw [←cut_length_sum n J h,normalizerProduct_add,left_length_cast n J h]
  rw [show -(J:ℤ)+(n+(J:ℤ)+1)=n+1 by ring]

theorem leftCut_det (F:FourierL2) (n:ℤ) (J:ℕ) :
    pairDet .compact (leftCut F n J)=1 :=
  block_det .compact (fun k=>F k) _ _ (fun _=>admissible_compact _)
theorem rightCut_det (F:FourierL2) (n:ℤ) (J:ℕ) :
    pairDet .compact (rightCut F n J)=1 :=
  block_det .compact (fun k=>F k) _ _ (fun _=>admissible_compact _)

theorem leftCut_a_support (F:FourierL2) (n:ℤ) (J:ℕ) :
    HasSupport (leftCut F n J).a (fun k=>k≤0) :=
  block_a_nonpos .compact (fun k=>F k) _ _
theorem rightCut_a_support (F:FourierL2) (n:ℤ) (J:ℕ) :
    HasSupport (rightCut F n J).a (fun k=>k≤0) :=
  block_a_nonpos .compact (fun k=>F k) _ _
theorem leftCut_b_support (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    HasSupport (leftCut F n J).b (fun k=>k≤n) := by
  intro k hk
  have hm:= (block_b_native .compact (fun k=>F k) (-(J:ℤ)) (n+(J:ℤ)+1).toNat) k hk
  change (-(J:ℤ)≤k ∧ k < -(J:ℤ)+((n+(J:ℤ)+1).toNat:ℤ)) at hm
  rw [left_length_cast n J h] at hm
  omega
theorem rightCut_b_support (F:FourierL2) (n:ℤ) (J:ℕ) :
    HasSupport (rightCut F n J).b (fun k=>n<k) :=
  support_weaken (block_b_native .compact (fun k=>F k) (n+1) _)
    (fun k hk=>by omega)
theorem rightCut_b_zero (F:FourierL2) (n:ℤ) (J:ℕ) (k:ℤ) (hk:k≤n) :
    coef (rightCut F n J).b k=0 :=
  coef_zero_of_support (rightCut_b_support F n J) (by omega)

theorem leftCut_a_const (F:FourierL2) (n:ℤ) (J:ℕ) :
    coef (leftCut F n J).a 0=(leftNormalizer F n J:ℂ) :=
  block_a_const .compact (fun k=>F k) _ _
theorem rightCut_a_const (F:FourierL2) (n:ℤ) (J:ℕ) :
    coef (rightCut F n J).a 0=(rightNormalizer F n J:ℂ) :=
  block_a_const .compact (fun k=>F k) _ _
theorem bilateral_a_const (F:FourierL2) (J:ℕ) :
    coef (bilateralPair F J).a 0=(bilateralNormalizer F J:ℂ) :=
  block_a_const .compact (fun k=>F k) _ _

theorem leftNormalizer_bounds (F:FourierL2) (n:ℤ) (J:ℕ) :
    0<leftNormalizer F n J ∧ leftNormalizer F n J≤1 :=
  ⟨normalizerProduct_pos .compact _ _ _ (fun _=>admissible_compact _),
   normalizerProduct_compact_le_one _ _ _⟩
theorem rightNormalizer_bounds (F:FourierL2) (n:ℤ) (J:ℕ) :
    0<rightNormalizer F n J ∧ rightNormalizer F n J≤1 :=
  ⟨normalizerProduct_pos .compact _ _ _ (fun _=>admissible_compact _),
   normalizerProduct_compact_le_one _ _ _⟩

/-- Actual coefficient at the last retained native index, with its genuine
positive diagonal normalization. -/
theorem leftCut_last_coef (F:FourierL2) (n:ℤ) (J:ℕ) (h:n.natAbs≤J) :
    coef (leftCut F n J).b n=(leftNormalizer F n J:ℂ)*F n := by
  have hn:0≤n+(J:ℤ):=by have hh:=(cut_index n J h).1;omega
  have hcast:((n+(J:ℤ)).toNat:ℤ)=n+(J:ℤ):=Int.toNat_of_nonneg hn
  have hL:(n+(J:ℤ)+1).toNat=(n+(J:ℤ)).toNat+1:=by
    have hh:=left_length_cast n J h
    omega
  have hindex:-(J:ℤ)+((n+(J:ℤ)).toNat:ℤ)=n:=by rw [hcast];ring
  unfold leftCut leftNormalizer
  rw [hL]
  have he:=block_last_coef .compact (fun k=>F k) (-(J:ℤ)) (n+(J:ℤ)).toNat
  rw [hindex] at he
  exact he

/-- Uniform strictly positive constant-product bound for an arbitrary
square-summable compact potential. -/
theorem normalizer_exp_lower (c:ℂ) :
    Real.exp (-‖c‖^2/2)≤normalizer .compact c := by
  let x:=‖c‖^2
  let y:=normalizer .compact c
  have hy:0<y:=normalizer_pos _ _ (admissible_compact _)
  have hsq:=normalizer_sq .compact c (admissible_compact c)
  change y^2*(1-(-1:ℝ)*x)=1 at hsq
  have h1:1+x≤Real.exp x:=by linarith [Real.add_one_le_exp x]
  have h2:1≤y^2*Real.exp x:=by
    have hh:=mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
    linarith
  have h3:Real.exp (-x)≤y^2:=by
    rw [Real.exp_neg,←one_div]
    apply (div_le_iff₀ (Real.exp_pos x)).mpr
    exact h2
  have h4:Real.exp (-x/2)^2=Real.exp (-x):=by
    rw [pow_two,←Real.exp_add]
    congr 1;ring
  change Real.exp (-x/2)≤y
  apply (sq_le_sq₀ (Real.exp_pos _).le hy.le).mp
  rwa [h4]

theorem normalizerProduct_exp_lower (F:ℤ→ℂ) (lo:ℤ) (len:ℕ) :
    Real.exp (-blockEnergy F lo len/2)≤normalizerProduct .compact F lo len := by
  induction len with
  | zero=>simp
  | succ len ih=>
    rw [normalizerProduct_succ,blockEnergy_succ,
      show -(blockEnergy F lo len+‖F (lo+(len:ℤ))‖^2)/2=
        -blockEnergy F lo len/2+-‖F (lo+(len:ℤ))‖^2/2 by ring,Real.exp_add]
    exact mul_le_mul ih (normalizer_exp_lower _)
      (Real.exp_pos _).le
      (normalizerProduct_pos .compact F lo len (fun _=>admissible_compact _)).le

theorem uniform_normalizer_lower (F:FourierL2) (lo:ℤ) (len:ℕ) :
    Real.exp (-‖F‖^2/2)≤normalizerProduct .compact (fun k=>F k) lo len := by
  apply le_trans (Real.exp_le_exp.mpr ?_) (normalizerProduct_exp_lower _ _ _)
  linarith [blockEnergy_le_total F lo len]

/-- Any actual bilateral Fourier-L2 limit has its nonpositive-frequency
diagonal support and nonvanishing normalized constant coefficient. -/
theorem bilateral_limit_a_geometry (F:FourierL2) (a:FourierL2)
    (ha:Tendsto (fun J=>l2Emb (bilateralPair F J).a) atTop (𝓝 a)) :
    (∀ k:ℤ,0<k→a k=0) ∧ (a 0).im=0 ∧
      Real.exp (-‖F‖^2/2)≤(a 0).re ∧ (a 0).re≤1 := by
  constructor
  · intro k hk
    have h:=l2_eval_tendsto ha k
    have he:∀ J:ℕ,l2Emb (bilateralPair F J).a k=0:=by
      intro J
      rw [l2Emb_apply]
      apply coef_zero_of_support (block_a_nonpos .compact (fun k=>F k) _ _)
      omega
    rw [show (fun J:ℕ=>l2Emb (bilateralPair F J).a k)=(fun _:ℕ=>(0:ℂ)) from funext he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have hz:=l2_eval_tendsto ha 0
    have hr:Tendsto (fun J=>(l2Emb (bilateralPair F J).a 0).re) atTop (𝓝 (a 0).re):=
      (Complex.continuous_re.tendsto _).comp hz
    have hi:Tendsto (fun J=>(l2Emb (bilateralPair F J).a 0).im) atTop (𝓝 (a 0).im):=
      (Complex.continuous_im.tendsto _).comp hz
    have he:∀ J:ℕ,(l2Emb (bilateralPair F J).a 0).im=0:=by
      intro J;rw [l2Emb_apply,bilateral_a_const,Complex.ofReal_im]
    rw [show (fun J:ℕ=>(l2Emb (bilateralPair F J).a 0).im)=(fun _:ℕ=>(0:ℝ)) from funext he] at hi
    refine ⟨tendsto_nhds_unique hi tendsto_const_nhds,?_⟩
    constructor
    · apply ge_of_tendsto' hr
      intro J
      rw [l2Emb_apply,bilateral_a_const,Complex.ofReal_re]
      exact uniform_normalizer_lower F _ _
    · apply le_of_tendsto' hr
      intro J
      rw [l2Emb_apply,bilateral_a_const,Complex.ofReal_re]
      exact normalizerProduct_compact_le_one _ _ _

#print axioms bilateral_cut
#print axioms leftCut_last_coef
#print axioms uniform_normalizer_lower
#print axioms bilateral_limit_a_geometry
end BaxterNLFT
end
