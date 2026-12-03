module
public import QubitSparseDetector
public import QubitLocalMaps

@[expose] public section
open Matrix Finset Complex PPTBoundary QubitCollar
open scoped ComplexOrder ComplexConjugate BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]

/-- Literal Schmidt rank at most two: a sum of two actual simple tensors. -/
def rankTwo (z:A×B→ℂ):Prop:=∃a c:A→ℂ,∃b d:B→ℂ,z=prodVec a b+prodVec c d
def twoBP (H:Matrix (A×B) (A×B) ℂ):Prop:=
  ∀ z:A×B→ℂ,rankTwo z→0≤(ses H z z).re

theorem rankTwo_prod (a:A→ℂ)(b:B→ℂ):rankTwo (prodVec a b):=by
  refine ⟨a,0,b,0,?_⟩
  ext i;simp [prodVec]
theorem rankTwo_smul (c:ℂ){z:A×B→ℂ}(h:rankTwo z):rankTwo (c •z):=by
  obtain ⟨a,s,b,t,rfl⟩:=h
  refine ⟨c •a,c •s,b,t,?_⟩
  ext i;simp [prodVec,mul_add,mul_assoc]
theorem rankTwo_pair (a c:A→ℂ)(b d:B→ℂ)(s t:ℂ):
    rankTwo (s •prodVec a b+t •prodVec c d):=by
  refine ⟨s •a,t •c,b,d,?_⟩
  ext i;simp [prodVec,mul_assoc]

theorem conj_ses {H:Matrix K K ℂ}(hh:H.IsHermitian)(u v:K→ℂ):
    conj (ses H u v)=ses H v u:=by
  change star (star u ⬝ᵥ(H*ᵥv))=star v ⬝ᵥ(H*ᵥu)
  exact hh.star_dotProduct_mulVec_comm u v
theorem ses_diag_im {H:Matrix K K ℂ}(hh:H.IsHermitian)(v:K→ℂ):(ses H v v).im=0:=
  Complex.conj_eq_iff_im.mp (conj_ses hh v v)

theorem gram_quadratic (H:Matrix K K ℂ)(u v:K→ℂ)(z:Fin 2→ℂ):
    ses (!![ses H u u,ses H u v;ses H v u,ses H v v]) z z=
    ses H (z 0 •u+z 1 •v) (z 0 •u+z 1 •v):=by
  simp only [ses_addl,ses_addr,ses_smull,ses_smulr]
  conv_lhs => unfold ses; simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,Pi.star_apply,Complex.star_def]
  simp only [ses,dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def]
  ring

/-- Two-block positivity implies the genuine Cauchy inequality on each
two-dimensional span of physical product vectors. -/
theorem pair_gram (H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:twoBP H)
    (a c:A→ℂ)(b d:B→ℂ):
    normSq (ses H (prodVec a b) (prodVec c d))≤
      (ses H (prodVec a b) (prodVec a b)).re*(ses H (prodVec c d) (prodVec c d)).re:=by
  let u:=prodVec a b
  let v:=prodVec c d
  let G:Matrix (Fin 2) (Fin 2) ℂ:=!![ses H u u,ses H u v;ses H v u,ses H v v]
  have gh:G.IsHermitian:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp only [G,conjTranspose_apply,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,Matrix.cons_val]
    all_goals exact conj_ses hh _ _
  have gp:G.PosSemidef:=Matrix.PosSemidef.of_dotProduct_mulVec_nonneg gh (fun z=>by
    change 0≤ses G z z
    rw [Complex.nonneg_iff]
    refine ⟨?_,(ses_diag_im gh z).symm⟩
    rw [show ses G z z=ses H (z 0 •u+z 1 •v) (z 0 •u+z 1 •v) from gram_quadratic H u v z]
    exact hb _ (rankTwo_pair a c b d _ _))
  have hd:= (Complex.nonneg_iff.mp gp.det_nonneg).1
  rw [Matrix.det_fin_two] at hd
  change 0≤(ses H u u*ses H v v-ses H u v*ses H v u).re at hd
  rw [←conj_ses hh u v,Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    ses_diag_im hh u,ses_diag_im hh v,zero_mul,sub_zero] at hd
  linarith

theorem trace_four_d (H:Matrix K K ℂ)(hh:H.IsHermitian)(u v:K→ℂ):
    (H*dyad u u*H*dyad v v).trace=normSq (ses H u v):=by
  rw [Matrix.mul_assoc (H*dyad u u) H (dyad v v)]
  have e (z:K→ℂ):H*dyad z z=dyad (H*ᵥz) z:=by
    rw [dyad,Matrix.mul_vecMulVec];rfl
  rw [e u,e v,trace_dd]
  change ses H u v*ses H v u=_
  rw [←conj_ses hh u v,Complex.mul_conj]

/-- The frame inequality uses actual finite product-projector sums, not a
spectral surrogate for separability. -/
theorem product_frame_bound (H C:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:twoBP H)
    (hc:Separable C):
    0≤(H*C).trace.re ∧ (H*C*H*C).trace.re≤((H*C).trace.re)^2:=by
  obtain ⟨N,w,x,y,hw,hC⟩:=hc
  let v (i:Fin N):A×B→ℂ:=prodVec (x i) (y i)
  have Csum:C=∑ i,w i •dyad (v i) (v i):=hC
  let e (i:Fin N):ℝ:=(ses H (v i) (v i)).re
  have ep (i:Fin N):0≤e i:=hb _ (rankTwo_prod (x i) (y i))
  have tr:(H*C).trace.re=∑i,w i*e i:=by
    rw [Csum,Matrix.mul_sum]
    simp only [Matrix.mul_smul,Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Complex.smul_re,trace_mul_d]
    rfl
  have tr2:(H*C*H*C).trace.re=
      ∑i,∑j,w i*w j*normSq (ses H (v i) (v j)):=by
    rw [Matrix.mul_assoc (H*C) H C,Csum,Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_sum,Complex.re_sum,
      Matrix.trace_smul,Complex.smul_re,←Matrix.mul_assoc,trace_four_d H hh,Complex.ofReal_re]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  rw [tr,tr2]
  refine ⟨sum_nonneg fun i _=>mul_nonneg (hw i) (ep i),?_⟩
  rw [pow_two,Finset.sum_mul]
  apply sum_le_sum;intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum;intro j _
  have e0:=pair_gram H hh hb (x i) (x j) (y i) (y j)
  change normSq (ses H (v i) (v j))≤e i*e j at e0
  calc _≤(w i*w j)*(e i*e j):=mul_le_mul_of_nonneg_left e0 (mul_nonneg (hw i) (hw j))
       _=_:=by ring

#print axioms pair_gram
#print axioms product_frame_bound
end
end SchmidtTwo
