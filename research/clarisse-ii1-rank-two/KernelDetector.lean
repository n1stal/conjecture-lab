module
public import ChartQuadratic
public import MovingKernel

@[expose] public section
open Matrix Finset Complex Filter
open D5.S3.Resource.CompositeCones
open scoped Topology ComplexOrder ComplexConjugate BigOperators Matrix.Norms.Elementwise
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem swap_ses (H:Matrix (A×B) (A×B) ℂ) (x y:A×B→ℂ) :
    ses (SongChen.flip H) (swapV x) (swapV y)=ses H x y := by
  simp only [ses,Matrix.mulVec,dotProduct,SongChen.flip,swapV,submatrix_apply,
    Fintype.sum_prod_type,Prod.swap_prod_mk,Pi.star_apply]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
  rw [Finset.sum_comm (f:=fun (y:B) (x':A)=>_)]
theorem swap_linf (x y:A×B→ℂ) : linf (swapV x) (swapV y)=linf x y := by
  simp only [linf,dotProduct,swapV,Fintype.sum_prod_type,Prod.swap_prod_mk,Pi.star_apply];rw [sum_comm]
theorem swap_prod (x:A→ℂ) (y:B→ℂ) : swapV (prodVec x y)=prodVec y x := by
  funext p;simp [swapV,prodVec,mul_comm]
theorem chart_membership (q:A×B→ℂ) (j:B) (x:A→ℂ) (y:B→ℂ) : isProduct (chart q j x y) := ⟨_,_,rfl⟩
theorem swap_product {w:B×A→ℂ} (hw:isProduct w) : isProduct (swapV w) := by
  obtain ⟨x,y,rfl⟩:=hw;exact ⟨y,x,swap_prod _ _⟩
theorem in_face_charts {q:A×B→ℂ} {H:Matrix (A×B) (A×B) ℂ}
    (hh:∀w,isProduct w→linf q w=0→0≤(ses H w w).re) :
    chartBP q H ∧ chartBP (swapV q) (SongChen.flip H) := by
  constructor
  · intro j x y;exact hh _ (chart_membership _ _ _ _) (chart_orthogonal _ _ _ _)
  · intro j x y
    let w:=chart (swapV q) j x y
    change 0≤(ses (SongChen.flip H) w w).re
    rw [show w=swapV (swapV w) from rfl,swap_ses]
    apply hh _ (swap_product (chart_membership _ _ _ _))
    rw [show q=swapV (swapV q) from rfl,swap_linf];exact chart_orthogonal _ _ _ _

theorem face_separates_identity {q:A×B→ℂ} {H:Matrix (A×B) (A×B) ℂ}
    (he:¬isProduct q) (hq:linf q q=1) (hH:H.IsHermitian) (hk:H*ᵥq=0)
    (hb:chartBP q H) (hb':chartBP (swapV q) (SongChen.flip H)) (ht:((rayHole q)*H).trace.re≤0) :
    H=0 := by
  have hm:massC q=1 := by simpa [massC,linf,dotProduct,Pi.star_apply,mul_comm] using hq
  obtain ⟨j,hj⟩:=chartPivot_exists he
  exact pure_hyperplane_chart_detector_zero hj (by simp [hq]) hH hk
    (chart_all_vanish hH hb hb' hm ht j)

variable {m n:ℕ}
local notation "M" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ

theorem kernel_detector {X:M} (hx:X.PosSemidef) (hns:¬Separable X) {r:ℝ} (hr:0≤r)
    {v:Fin m×Fin n→ℂ} (hv:linf v v=1) (hk:(X-r • (1:M))*ᵥv=0) :
    ∃ Z:M, ‖Z‖=1 ∧ Z.IsHermitian ∧ Z*ᵥv=0 ∧ chartBP v Z ∧
      chartBP (swapV v) (SongChen.flip Z) ∧ ((X-r • (1:M))*Z).trace.re<0 := by
  obtain ⟨W,hW,tw,bp,neg⟩:=normalized_detector_exists hx hns
  let Y:=X-r • (1:M)
  let R:=rayHole v
  have hy:Y.IsHermitian := by unfold Y Matrix.IsHermitian; simp [hx.isHermitian.eq]
  have rr:R.IsHermitian:=hole_hermitian v
  obtain ⟨yl,yr⟩:=hole_kill_matrix hy hk
  let C:=R*W*R
  have hc:C.IsHermitian := by change (R*W*R)ᴴ=_;simp [C,rr.eq,hW.eq,Matrix.mul_assoc]
  have cn:(Y*C).trace.re<0 := by
    have h: (Y*C).trace=(Y*W).trace := by
      change (Y*(R*W*R)).trace=_
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,show Y*R=Y from yr,trace_mul_cycle,
        show R*Y=Y from yl]
    rw [h]; dsimp [Y];simp only [sub_mul,smul_mul_assoc,one_mul,trace_sub,trace_smul,
      Complex.sub_re,Complex.smul_re,tw,Complex.one_re,smul_eq_mul,mul_one];linarith
  have c0:C≠0 := by rintro ho;simp [ho] at cn
  let s:ℝ:=‖C‖⁻¹
  have hs:0<s:=inv_pos.mpr (norm_pos_iff.mpr c0)
  let Z:=s • C
  have hb : ∀w,isProduct w→linf v w=0→0≤(ses Z w w).re := by
    intro w pw ho
    obtain ⟨x,y,hxy⟩:=pw
    have hf : R*ᵥw=w:=hole_fix ho
    have form : ses C w w=ses W (R*ᵥw) (R*ᵥw) := by
      simp [C,ses,star_mulVec,mulVec_mulVec,←dotProduct_mulVec,vecMul_vecMul,rr.eq,mul_assoc]
    have sc:ses Z w w=s • ses C w w := by simp [Z,ses,smul_mulVec,dotProduct_smul]
    rw [sc,form,hf,Complex.smul_re,hxy]
    exact mul_nonneg hs.le (bp x y)
  obtain ⟨c1,c2⟩:=in_face_charts hb
  refine ⟨Z,norm_smul_inv_norm (𝕜:=ℝ) c0,?_,?_,c1,c2,?_⟩
  · change (s • C)ᴴ=_;simp [Z,hc.eq]
  · change (s • (R*W*R))*ᵥv=0;simp [smul_mulVec,←Matrix.mulVec_mulVec,R,hole_null hv]
  · change (Y*(s • C)).trace.re<0
    rw [mul_smul_comm,trace_smul,Complex.smul_re];exact mul_neg_of_pos_of_neg hs cn

end
end PPTBoundary
