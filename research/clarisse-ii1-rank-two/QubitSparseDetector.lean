module
public import QubitFrobeniusBall
public import QubitSchur

@[expose] public section
open Matrix Finset Complex PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {J:Type*} [Fintype J] [DecidableEq J]
theorem trace_blocks (A B C D:Matrix J J ℂ):(fromBlocks A B C D).trace=A.trace+D.trace:=by
  rw [Matrix.trace,Fintype.sum_sum_type];rfl
theorem trace_mul_d (A:Matrix J J ℂ) (v w:J→ℂ):(A*dyad v w).trace=ses A w v:=by
  rw [dyad,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm];rfl
theorem adj_d (v w:J→ℂ):(dyad v w)ᴴ=dyad w v:=by ext i j;simp [conjTranspose_apply];ring
theorem trace_dd (u v w z:J→ℂ):(dyad u v*dyad w z).trace=linf v w*linf z u:=by
  rw [trace_mul_d,ses,dyad_mulVec_eq,dotProduct_smul];rfl
theorem ses_adj (A:Matrix J J ℂ) (u v:J→ℂ):ses Aᴴ v u=conj (ses A u v):=by
   simp only [ses,Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum,map_mul,Pi.star_apply,
     Complex.star_def,Complex.conj_conj,conjTranspose_apply]
   rw [Finset.sum_comm];apply sum_congr rfl;intro i _
   apply sum_congr rfl;intro j _;ring

def realBlockW (a b:ℝ) (u v l r:J→ℂ):Matrix (J⊕J) (J⊕J) ℂ:=
  fromBlocks (a^2 • dyad u u) ((-a*b) • dyad l r) ((-a*b) • dyad r l) (b^2 • dyad v v)
theorem realBlock_herm (a b:ℝ) (u v l r:J→ℂ):(realBlockW a b u v l r).IsHermitian:=by
  simp [realBlockW,Matrix.IsHermitian,fromBlocks_conjTranspose,adj_d]
theorem realBlock_trace (a b:ℝ) (u v l r:J→ℂ) (hu:linf u u=1) (hv:linf v v=1) (hab:a^2+b^2=1):
   (realBlockW a b u v l r).trace=1:=by
  rw [realBlockW,trace_blocks,trace_smul,trace_smul,trace_dyad,trace_dyad,hu,hv]
  simpa [Complex.real_smul] using congrArg Complex.ofReal hab
theorem realBlock_purity (a b:ℝ) (u v l r:J→ℂ) (hu:linf u u=1) (hv:linf v v=1)
    (hl:linf l l=1) (hr:linf r r=1) (hab:a^2+b^2=1):purity (realBlockW a b u v l r)=1:=by
  rw [purity,realBlockW,fromBlocks_multiply,trace_blocks,trace_add,trace_add]
  simp only [smul_mul_assoc,mul_smul_comm,trace_smul,trace_dd,hu,hv,hl,hr,mul_one,Complex.add_re,Complex.smul_re,Complex.one_re]
  simp only [smul_eq_mul,mul_one]
  nlinarith only [congrArg (fun t:ℝ=>t^2) hab]
theorem realBlock_score (A B C:Matrix J J ℂ) (a b:ℝ) (u v l r:J→ℂ):
 (fromBlocks A B Bᴴ C * realBlockW a b u v l r).trace.re=
   a^2*(ses A u u).re+b^2*(ses C v v).re-2*a*b*(ses B l r).re:=by
  rw [realBlockW,fromBlocks_multiply,trace_blocks,trace_add,trace_add]
  simp only [mul_smul_comm,trace_smul,trace_mul_d,ses_adj,Complex.add_re,Complex.smul_re,Complex.conj_re]
  ring
theorem frob_localize_from_score {I:Type*}[Fintype I][DecidableEq I] {X Z:Matrix I I ℂ} (hX:X.IsHermitian)
    (hZ:Z.IsHermitian) (ht:Z.trace=1) (hf:purity Z=1) (hs:(X*Z).trace.re<0):
      eFrob (X-1+Z)<eFrob (X-1)-1:=by
   have h:=((hX.sub Matrix.isHermitian_one).add hZ).eq
   have g:=(hX.sub Matrix.isHermitian_one).eq
   rw [eFrob,←hsNormSq_sum,h,eFrob,←hsNormSq_sum,g,add_mul,mul_add,mul_add,trace_add,trace_add,trace_add]
   rw [Matrix.trace_mul_comm Z (X-1)]
   simp only [sub_mul,one_mul,trace_sub,ht,Complex.add_re,Complex.sub_re,Complex.one_re]
   unfold purity at hf
   linarith
#print axioms realBlock_score
#print axioms realBlock_purity
#print axioms frob_localize_from_score
end
end QubitCollar
