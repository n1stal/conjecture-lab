module
public import HoleMoments

@[expose] public section
open Matrix Finset Complex SongChen
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def chartGram (q:A×B→ℂ) (x:A→ℂ) : Matrix (A×B) (A×B) ℂ :=
  fun p r=>∑j,∑k,let w:=chart q j x (Pi.single k 1); w p*conj (w r)
theorem chartGram_apply (q:A×B→ℂ) (x:A→ℂ) (i k:A) (a b:B) :
    chartGram q x (i,a) (k,b)=2*((if a=b then 1 else 0)*
      (∑j,(x i*conj (x k))*(conj (colForm q j x)*colForm q j x))-
       (x i*conj (x k))*(conj (colForm q a x)*colForm q b x)) := by
  have he : chartGram q x (i,a) (k,b)=(x i*conj (x k))*
       (∑j,∑l,wedge (fun b=>colForm q b x) j l a*conj (wedge (fun b=>colForm q b x) j l b)) := by
    unfold chartGram
    simp only [chart_std_q,prodVec,map_mul,Finset.mul_sum]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l _; ring
  rw [he,wedge_gram]; simp only [←Finset.mul_sum];ring

def chartAverage (q:A×B→ℂ) (U:unitary (Matrix A A ℂ)) : Matrix (A×B) (A×B) ℂ :=
  fun p r=>correctedMean fun y=>chartGram q ((U:Matrix A A ℂ)*ᵥy) p r
def massC (q:A×B→ℂ) : ℂ := ∑p,q p*conj (q p)
def margA (q:A×B→ℂ) (i k:A) : ℂ := ∑j,q (i,j)*conj (q (k,j))
def margB (q:A×B→ℂ) (a b:B) : ℂ := ∑r,q (r,a)*conj (q (r,b))
def swapV (q:A×B→ℂ) : B×A→ℂ := fun p=>q p.swap

theorem chartAverage_formula (q:A×B→ℂ) (U:unitary (Matrix A A ℂ)) (i k:A) (a b:B) :
    chartAverage q U (i,a) (k,b)=2*((if a=b then 1 else 0)*
      ((if i=k then 1 else 0)*massC q+margA q i k)-
      ((if i=k then 1 else 0)*margB q a b+q (i,a)*conj (q (k,b)))) := by
  unfold chartAverage
  simp only [chartGram_apply,correctedMean_const_mul,correctedMean_sub,correctedMean_sum,
    mean_four_contracted,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum]
  congr 1
  have hm : (∑j,∑r,q (r,j)*conj (q (r,j)))=massC q := by
    rw [sum_comm];simp [massC,Fintype.sum_prod_type]
  rw [hm]; rfl

theorem massC_swap (q:A×B→ℂ) : massC (swapV q)=massC q := by
  simp only [massC,swapV,Fintype.sum_prod_type,Prod.swap_prod_mk]; rw [sum_comm]
theorem two_design_identity (q:A×B→ℂ) (U:unitary (Matrix A A ℂ))
    (V:unitary (Matrix B B ℂ)) : chartAverage q U+SongChen.flip (chartAverage (swapV q) V)=
      4 • (massC q • (1:Matrix (A×B) (A×B) ℂ)-dyad q q) := by
  ext ⟨i,a⟩ ⟨k,b⟩
  simp only [Matrix.add_apply,SongChen.flip,submatrix_apply,Prod.swap_prod_mk,
    chartAverage_formula,massC_swap,margA,margB,swapV,Matrix.smul_apply,
    nsmul_eq_mul,Matrix.sub_apply,smul_eq_mul,Matrix.one_apply,Prod.mk.injEq,dyad_apply]
  by_cases e:i=k <;> by_cases h:a=b <;> simp [e,h]; all_goals ring

theorem Gram_trace_form (q:A×B→ℂ) (H:Matrix (A×B) (A×B) ℂ) (x:A→ℂ) :
    ((chartGram q x)*H).trace=∑j,∑k,ses H (chart q j x (Pi.single k 1)) (chart q j x (Pi.single k 1)) := by
  have eqG : chartGram q x=∑j,∑k,dyad (chart q j x (Pi.single k 1)) (chart q j x (Pi.single k 1)) := by
    ext p r; simp [chartGram,Matrix.sum_apply,dyad_apply]
  rw [eqG]; simp only [Finset.sum_mul,Matrix.trace_sum]
  apply sum_congr rfl; intro j _;apply sum_congr rfl;intro k _
  simp [dyad,ses,vecMulVec_mul,trace_vecMulVec,dotProduct_mulVec, dotProduct_comm (chart _ _ _ _)]

theorem average_trace_form (q:A×B→ℂ) (H:Matrix (A×B) (A×B) ℂ) (U:unitary (Matrix A A ℂ)) :
    ((chartAverage q U)*H).trace=correctedMean (fun y=>∑j,∑k,
      ses H (chart q j ((U:Matrix A A ℂ)*ᵥy) (Pi.single k 1))
       (chart q j ((U:Matrix A A ℂ)*ᵥy) (Pi.single k 1))) := by
  simp only [←Gram_trace_form,Matrix.trace,diag_apply,Matrix.mul_apply,chartAverage]
  simp only [correctedMean_sum]
  apply sum_congr rfl;intro p _;apply sum_congr rfl;intro r _
  simp only [mul_comm _ (H r p),correctedMean_const_mul]
end
end PPTBoundary
