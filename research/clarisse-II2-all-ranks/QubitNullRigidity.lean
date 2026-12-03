module
public import QubitNullSection
public import QubitSparseDetector

@[expose] public section
open Matrix Complex Finset PPTBoundary SongChen
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 250000
variable {K:Type*}[Fintype K][DecidableEq K]
abbrev KM K:=Matrix K K ℂ
theorem self_linf_r (y:K→ℂ):linf y y=((∑ i,normSq (y i)):ℝ):=by
  apply Complex.ext
  · simp [linf,dotProduct,Pi.star_apply,Complex.normSq_apply,Complex.mul_re]
  · simp [linf,dotProduct,Pi.star_apply,Complex.mul_im,mul_comm]
theorem normsum_pos {y:K→ℂ}(hy:y≠0):0<∑i,normSq (y i):=by
  have hn:0≤∑i,normSq (y i):=sum_nonneg fun _ _=>normSq_nonneg _
  apply lt_of_le_of_ne hn
  intro eq;apply linf_self_ne_zero y hy;rw [self_linf_r,←eq,ofReal_zero]
theorem dyad_mul_dyad (x y u v:K→ℂ):dyad x y*dyad u v=linf y u •dyad x v:=by
  ext i j
  simp only [Matrix.mul_apply,dyad_apply,Matrix.smul_apply,smul_eq_mul,linf,dotProduct,Pi.star_apply]
  calc
    _=∑k,(conj (y k)*u k)*(x i*conj (v j)):=by apply sum_congr rfl;intro k _;ring
    _=_:=by rw [←sum_mul];rfl
theorem complement_ray_psd (y:K→ℂ)(hy:y≠0):
    (1-((∑i,normSq (y i))⁻¹:ℝ) •dyad y y).PosSemidef:=by
  let s:ℝ:=∑i,normSq (y i)
  let P:KM K:=s⁻¹ •dyad y y
  have hp:P.IsHermitian:=by
    rw [Matrix.IsHermitian,show P=s⁻¹ •dyad y y from rfl,conjTranspose_smul,(dyad_self_hermitian y).eq]
    rfl
  have hs:s≠0:=(normsum_pos hy).ne'
  have eq:P*P=P:=by
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,dyad_mul_dyad,self_linf_r]
    change s⁻¹ • (s⁻¹ • ((s:ℂ) •dyad y y))=s⁻¹ •dyad y y
    congr 1
    ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv]
    have hh:(s:ℂ)≠0:=by exact_mod_cast hs
    field_simp
  have h:(1-P)ᴴ*(1-P)=1-P:=by
    rw [conjTranspose_sub,conjTranspose_one,hp.eq]
    simp [Matrix.sub_mul,Matrix.mul_sub,eq]
  change (1-P).PosSemidef
  rw [←h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
theorem quad_eq_ses (H:KM K)(y:K→ℂ):quad H y=ses H y y:=by rw [SongChen.quad_eq_dot];rfl

theorem null_nonnegative (H:KM K)(hH:H.IsHermitian)(f:KM K→ₗ[ℝ]ℝ)
    (hf:∀y:K→ℂ,quad H y=0→0≤f (dyad y y))
    (M:KM K)(hM:M.PosSemidef)(hz:(M*H).trace=0):0≤f M:=by
  obtain ⟨z,hz',eq⟩:=hermitian_null_section hM hH hz
  have re:((Fintype.card (K→Fin 4):ℂ)⁻¹ • ∑θ,dyad (z θ) (z θ):KM K)=
      ((Fintype.card (K→Fin 4):ℝ)⁻¹) • ∑θ,dyad (z θ) (z θ):=by
    ext i j;simp [Complex.real_smul,Complex.ofReal_inv]
  rw [eq,re,map_smul,map_sum,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun θ _=>hf _ (hz' θ))
theorem null_identity_nonnegative (H:KM K)(hH:H.IsHermitian)(ht:H.trace=0)
    (f:KM K→ₗ[ℝ]ℝ)(hf:∀y:K→ℂ,quad H y=0→0≤f (dyad y y)):
    0≤f 1:=null_nonnegative H hH f hf 1 Matrix.PosSemidef.one (by simpa)
theorem null_identity_rigid (H:KM K)(hH:H.IsHermitian)(ht:H.trace=0)
    (f:KM K→ₗ[ℝ]ℝ)(hf:∀y:K→ℂ,quad H y=0→0≤f (dyad y y))(h:f 1=0)
    (y:K→ℂ)(hy:quad H y=0):f (dyad y y)=0:=by
  by_cases hz:y=0
  · simp [hz,dyad]
  let t:ℝ:=(∑i,normSq (y i))⁻¹
  have hp:0<t:=inv_pos.mpr (normsum_pos hz)
  have hpsd:(1-t •dyad y y).PosSemidef:=complement_ray_psd y hz
  have hn:(dyad y y*H).trace=0:=by rw [Matrix.trace_mul_comm,trace_mul_d,←quad_eq_ses,hy]
  have q:((1-t •dyad y y)*H).trace=0:=by
    simp [Matrix.sub_mul,smul_mul_assoc,Matrix.trace_sub,Matrix.trace_smul,ht,hn]
  have k:=null_nonnegative H hH f hf _ hpsd q
  simp [map_sub,map_smul,smul_eq_mul,h] at k
  have g:=hf y hy
  exact le_antisymm (nonpos_of_mul_nonpos_right k hp) g
#print axioms null_identity_rigid
end
end QubitCollar

