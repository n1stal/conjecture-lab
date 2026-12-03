module
public import SymConditional

@[expose] public section
open Matrix Finset Complex SongChen
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def chartBP (q:A×B→ℂ) (H:Matrix (A×B) (A×B) ℂ) : Prop :=
  ∀j x y,0≤(ses H (chart q j x y) (chart q j x y)).re
def chartSum (q:A×B→ℂ) (H:Matrix (A×B) (A×B) ℂ) (x:A→ℂ) : ℂ :=
  ∑j,∑k,ses H (chart q j x (Pi.single k 1)) (chart q j x (Pi.single k 1))
theorem chartSum_nn {q:A×B→ℂ} {H:Matrix (A×B) (A×B) ℂ} (hb:chartBP q H) (x:A→ℂ) :
    0≤(chartSum q H x).re := by
  simp only [chartSum,Complex.re_sum]
  exact sum_nonneg (fun j _=>sum_nonneg (fun k _=>hb j x _))
theorem trace_flip_pair (H:Matrix (A×B) (A×B) ℂ) (K:Matrix (B×A) (B×A) ℂ) :
    ((SongChen.flip K)*H).trace=(K*SongChen.flip H).trace := by
  have hh:=Matrix.submatrix_mul_equiv K (SongChen.flip H) Prod.swap (Equiv.prodComm _ _) Prod.swap
  change (K.submatrix Prod.swap Prod.swap*(SongChen.flip H).submatrix Prod.swap Prod.swap).trace=_
  rw [show (K.submatrix Prod.swap Prod.swap*(SongChen.flip H).submatrix Prod.swap Prod.swap)=SongChen.flip (K*SongChen.flip H) from hh]
  exact trace_flip _

theorem chart_basis_vanish {q:A×B→ℂ} {H:Matrix (A×B) (A×B) ℂ}
    (hb:chartBP q H) (hb':chartBP (swapV q) (SongChen.flip H))
    (hm:massC q=1) (ht:((1-dyad q q)*H).trace.re≤0)
    (U:unitary (Matrix A A ℂ)) (i:A) (j k:B) :
    (ses H (chart q j ((U:Matrix A A ℂ)*ᵥPi.single i 1) (Pi.single k 1))
      (chart q j ((U:Matrix A A ℂ)*ᵥPi.single i 1) (Pi.single k 1))).re=0 := by
  let V:unitary (Matrix B B ℂ):=1
  let f := fun x=>chartSum q H ((U:Matrix A A ℂ)*ᵥx)
  let g := fun y=>chartSum (swapV q) (SongChen.flip H) ((V:Matrix B B ℂ)*ᵥy)
  have hf (x) : 0≤(f x).re := chartSum_nn hb _
  have hg (y) : 0≤(g y).re := chartSum_nn hb' _
  have iden:=congrArg (fun M:Matrix (A×B) (A×B) ℂ=>(M*H).trace.re) (two_design_identity q U V)
  simp only [hm,one_smul,add_mul,trace_add,Complex.add_re,trace_flip_pair,average_trace_form,
    smul_mul_assoc,trace_smul] at iden
  have ha : (correctedMean f).re+(correctedMean g).re=4*((1-dyad q q)*H).trace.re := by
    change (correctedMean f).re+(correctedMean g).re=(4 • ((1-dyad q q)*H).trace).re at iden
    norm_num [nsmul_eq_mul,Complex.mul_re] at iden ⊢; exact iden
  have hz : (correctedMean f).re=0 := by linarith [correctedMean_re_nonneg f hf,correctedMean_re_nonneg g hg]
  have hi:=correctedMean_re_zero_basis f hf hz i
  change (chartSum q H _).re=0 at hi
  simp only [chartSum,Complex.re_sum] at hi
  apply (sum_eq_zero_iff_of_nonneg (fun k _=>hb j _ _)).mp _ k (mem_univ k)
  exact (sum_eq_zero_iff_of_nonneg (fun l _=>sum_nonneg (fun s _=>hb l _ _))).mp hi j (mem_univ j)

theorem chart_scale (q:A×B→ℂ) (j:B) (c:ℂ) (x:A→ℂ) (y:B→ℂ) :
    chart q j (c • x) y=(c*c) • chart q j x y := by
  have ct : contraction q (c • x) y=c*contraction q x y := by
    simp only [contraction,colForm_smul,mul_assoc,Finset.mul_sum]
  ext p
  simp [chart,prodVec,colForm_smul,ct]
  ring

def chartOp (q:A×B→ℂ) (j:B) (x:A→ℂ) : Matrix (A×B) B ℂ :=
  fun p k =>chart q j x (Pi.single k 1) p
theorem chartOp_mul (q:A×B→ℂ) (j:B) (x:A→ℂ) (y:B→ℂ) :
    chartOp q j x *ᵥ y=chart q j x y := by
  funext p
  simp only [chartOp,chart,prodVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,contraction_single,
    Matrix.mulVec,dotProduct,Pi.single_apply,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,
    ite_mul,mul_zero,zero_mul,mul_one,one_mul,sum_ite_irrel,Fintype.sum_ite_eq]
  split_ifs <;> simp_all [contraction,Finset.mul_sum,mul_assoc]

theorem chart_all_vanish {q:A×B→ℂ} {H:Matrix (A×B) (A×B) ℂ} (hh:H.IsHermitian)
    (hb:chartBP q H) (hb':chartBP (swapV q) (SongChen.flip H)) (hm:massC q=1)
    (ht:((1-dyad q q)*H).trace.re≤0) (j:B) (x:A→ℂ) (y:B→ℂ) :
    ses H (chart q j x y) (chart q j x y)=0 := by
  by_cases h0:x=0
  · subst x; have he : chart q j 0 y=0 := by funext p; simp [chart,prodVec]
    simp [he,ses]
  obtain ⟨U,i,c,hx⟩:=vector_unitary_column h0
  let L:=chartOp q j x
  let D:=Lᴴ*H*L
  have hD:D.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul L hh
  have trf (y:B→ℂ) : ses D y y=ses H (chart q j x y) (chart q j x y) := by
    rw [←chartOp_mul]
    simp [D,L,ses,Matrix.star_mulVec,Matrix.mulVec_mulVec,←dotProduct_mulVec,
      Matrix.vecMul_vecMul,Matrix.mul_assoc]
  have ps:D.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD; intro y
    change 0≤ses D y y
    exact Complex.nonneg_iff.2 ⟨by rw [trf];exact hb _ _ _,
      (hD.im_star_dotProduct_mulVec_self y).symm⟩
  have diag0 (k:B) : D k k=0 := by
    rw [←ses_coord D k k,trf,hx,chart_scale,ses_smull,ses_smulr]
    have h:=chart_basis_vanish hb hb' hm ht U i j k
    have hz : ses H (chart q j ((U:Matrix A A ℂ)*ᵥPi.single i 1) (Pi.single k 1))
       (chart q j ((U:Matrix A A ℂ)*ᵥPi.single i 1) (Pi.single k 1))=0 :=
      Complex.ext h (hh.im_star_dotProduct_mulVec_self _)
    rw [hz,mul_zero,mul_zero]
  have hd0 : D=0 := ps.trace_eq_zero_iff.mp (by simp [trace,diag_apply,diag0])
  rw [←trf,hd0]; simp [ses]
end
end PPTBoundary
