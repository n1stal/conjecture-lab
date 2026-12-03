module
public import CofactorFrameMargin

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B]

/-- Euclidean norm, not the sup norm of the raw coordinate function. -/
def eNorm (v:K→ℂ):ℝ:=‖(WithLp.toLp 2 v:EuclideanSpace ℂ K)‖

theorem eNorm_nonneg (v:K→ℂ):0≤eNorm v:=norm_nonneg _
theorem eNorm_sq(v:K→ℂ):eNorm v^2=SchmidtTwo.mass v:=by
  rw [eNorm,EuclideanSpace.norm_sq_eq]
  simp only [SchmidtTwo.mass,Complex.normSq_eq_norm_sq]
theorem eNorm_unit {v:K→ℂ}(h:SchmidtTwo.mass v=1):eNorm v=1:=by
  have h2:=eNorm_sq v
  have hn:=eNorm_nonneg v
  nlinarith
theorem inner_toLp_eq (v w:K→ℂ):
    ⟪(WithLp.toLp 2 v:EuclideanSpace ℂ K),WithLp.toLp 2 w⟫_ℂ=linf v w:=by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply',linf,dotProduct]
  rfl
theorem linf_cauchy(v w:K→ℂ):‖linf v w‖≤eNorm v*eNorm w:=by
  rw [←inner_toLp_eq]
  exact norm_inner_le_norm _ _
theorem eNorm_add(v w:K→ℂ):eNorm (v+w)≤eNorm v+eNorm w:=by
  exact norm_add_le (WithLp.toLp 2 v:EuclideanSpace ℂ K) (WithLp.toLp 2 w)
theorem eNorm_sub(v w:K→ℂ):eNorm (v-w)≤eNorm v+eNorm w:=by
  exact norm_sub_le (WithLp.toLp 2 v:EuclideanSpace ℂ K) (WithLp.toLp 2 w)
theorem eNorm_sub_symm(v w:K→ℂ):eNorm (v-w)=eNorm (w-v):=by
  exact norm_sub_rev (WithLp.toLp 2 v:EuclideanSpace ℂ K) (WithLp.toLp 2 w)
theorem eNorm_smul(c:ℂ)(v:K→ℂ):eNorm (c •v)=‖c‖*eNorm v:=by
  exact norm_smul c (WithLp.toLp 2 v:EuclideanSpace ℂ K)
theorem eNorm_zero:eNorm (0:K→ℂ)=0:=by
  have h:=eNorm_sq (0:K→ℂ)
  simp [SchmidtTwo.mass] at h
  nlinarith [eNorm_nonneg (0:K→ℂ)]
theorem eNorm_eq_zero_iff(v:K→ℂ):eNorm v=0↔v=0:=by
  unfold eNorm
  rw [norm_eq_zero]
  constructor
  · intro h
    exact WithLp.toLp_injective 2 h
  · rintro rfl
    rfl
theorem eNorm_sub_pow(v w:K→ℂ):
    eNorm (v-w)^2=SchmidtTwo.mass v+SchmidtTwo.mass w-2*(linf v w).re:=by
  have h:=norm_sub_sq (𝕜:=ℂ) (WithLp.toLp 2 v:EuclideanSpace ℂ K) (WithLp.toLp 2 w)
  rw [inner_toLp_eq] at h
  change eNorm (v-w)^2=eNorm v^2-2*(linf v w).re+eNorm w^2 at h
  rw [eNorm_sq v,eNorm_sq w] at h
  linarith
theorem eNorm_triangle_sub(v w z:K→ℂ):eNorm (v-z)≤eNorm (v-w)+eNorm (w-z):=by
  rw [show v-z=(v-w)+(w-z) by abel]
  exact eNorm_add _ _
theorem eNorm_product[DecidableEq A][DecidableEq B](a:A→ℂ)(b:B→ℂ):eNorm (prodVec a b)=eNorm a*eNorm b:=by
  have h:=SchmidtTwo.linf_tensor a a b b
  rw [SchmidtTwo.linf_mass (prodVec a b),SchmidtTwo.linf_mass a,SchmidtTwo.linf_mass b,←Complex.ofReal_mul] at h
  have h2:=Complex.ofReal_injective h
  rw [←eNorm_sq (prodVec a b),←eNorm_sq a,←eNorm_sq b] at h2
  have hn:=eNorm_nonneg (prodVec a b)
  have hab:=mul_nonneg (eNorm_nonneg a) (eNorm_nonneg b)
  exact (sq_le_sq₀ hn hab).mp (by rw [mul_pow]; exact h2.le) |>.antisymm
    ((sq_le_sq₀ hab hn).mp (by rw [mul_pow]; exact h2.ge))

theorem linf_sub_left(v w z:K→ℂ):linf (v-w) z=linf v z-linf w z:=by
  simp [linf,sub_dotProduct]
theorem linf_sub_right(v w z:K→ℂ):linf v (w-z)=linf v w-linf v z:=by
  simp [linf,dotProduct_sub]
theorem linf_smul_r(c:ℂ)(v w:K→ℂ):linf v (c •w)=c*linf v w:=by
  simp [linf,dotProduct_smul,smul_eq_mul]
theorem linf_smul_l(c:ℂ)(v w:K→ℂ):linf (c •v) w=conj c*linf v w:=by
  simp [linf,smul_dotProduct,smul_eq_mul]

/-- Exact phase alignment, including the zero-overlap case. -/
theorem eNorm_phase (v w:K→ℂ):∃c:ℂ,‖c‖=1∧
    eNorm (v-c •w)^2=SchmidtTwo.mass v+SchmidtTwo.mass w-2*‖linf v w‖:=by
  by_cases hz:linf v w=0
  · refine ⟨1,by simp,?_⟩
    simp [eNorm_sub_pow,hz]
  · let c:ℂ:=conj (linf v w)/(‖linf v w‖:ℂ)
    have hn:‖linf v w‖≠0:=norm_ne_zero_iff.mpr hz
    have hc:‖c‖=1:=by simp [c,norm_div,hn,norm_conj,abs_of_nonneg (norm_nonneg _)]
    have hm:c*linf v w=(‖linf v w‖:ℂ):=by
      unfold c
      rw [div_mul_eq_mul_div,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      field_simp
    refine ⟨c,hc,?_⟩
    rw [eNorm_sub_pow,linf_smul_r,hm,Complex.ofReal_re,←eNorm_sq (c •w),eNorm_smul,hc,one_mul,eNorm_sq]

end
end SchmidtCollar
#print axioms SchmidtCollar.eNorm_phase
