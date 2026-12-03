module
public import F12State
public import Mathlib.Analysis.Matrix.Order
@[expose] public section
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open Matrix
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

section Generic
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem proj_pos (u:Ket ι) : (proj u).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star u

theorem proj_exp (u:Ket ι) (E:Op ι) :
    Matrix.trace (proj u*E)=star u ⬝ᵥ (E*ᵥu) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,dotProduct,Matrix.mulVec,proj,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi; apply Finset.sum_congr rfl; intro j hj
  simp; ring

theorem norm2_nonneg (u:Ket ι) : 0≤norm2 u :=
  Finset.sum_nonneg fun i _=>Complex.normSq_nonneg _
theorem norm2_zero_iff (u:Ket ι) : norm2 u=0 ↔ u=0 := by
  unfold norm2
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _=>Complex.normSq_nonneg _)]
  simp [Complex.normSq_eq_zero,funext_iff]

theorem proj_scale (u:Ket ι) (r:ℝ) :
    proj (fun i=>(r:ℂ)*u i) = ((r*r:ℝ):ℂ) • proj u := by
  ext i j; simp [proj,star_mul,Complex.star_def,Complex.ofReal_mul]; ring

theorem norm2_scale (u:Ket ι) (r:ℝ) :
    norm2 (fun i=>(r:ℂ)*u i)=r*r*norm2 u := by
  simp [norm2,Complex.normSq_mul,Complex.normSq_ofReal,Finset.mul_sum]

theorem normalized_ket (u:Ket ι) (hu:u≠0) :
    UnitKet (fun i=>((1/(Real.sqrt (norm2 u)):ℝ):ℂ)*u i) := by
  have hp : 0<norm2 u := lt_of_le_of_ne (norm2_nonneg u) (Ne.symm (mt (norm2_zero_iff u).mp hu))
  have hr:=Real.sq_sqrt (le_of_lt hp)
  have hs:=Real.sqrt_pos.2 hp
  unfold UnitKet
  rw [norm2_scale]
  field_simp [hs.ne']
  nlinarith

/-- Positivity against every physical normalized pure ket is positivity of the actual matrix. -/
theorem pos_of_unit_tests {E:Op ι} (hE:E.IsHermitian)
    (h:∀u:Ket ι,UnitKet u→0≤(Matrix.trace (proj u*E)).re) : E.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hE
  intro u
  rw [←proj_exp,RCLike.nonneg_iff]
  constructor
  · by_cases hu:u=0
    · have hz : proj (0:Ket ι)=0:=by ext i j; simp [proj]
      rw [hu,hz,Matrix.zero_mul,Matrix.trace_zero]
      norm_num
    have hp : 0<norm2 u := lt_of_le_of_ne (norm2_nonneg u) (Ne.symm (mt (norm2_zero_iff u).mp hu))
    let r:=1/Real.sqrt (norm2 u)
    have hr : 0<r := one_div_pos.mpr (Real.sqrt_pos.2 hp)
    have ht:=h _ (normalized_ket u hu)
    change 0≤(Matrix.trace (proj (fun i=>(r:ℂ)*u i)*E)).re at ht
    rw [proj_scale,Matrix.smul_mul,Matrix.trace_smul] at ht
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at ht
    exact nonneg_of_mul_nonneg_right ht (mul_pos hr hr)
  · have ht:=trace_herm_mul_real (proj_herm u) hE
    have hh:=congrArg Complex.im ht
    simpa using hh.symm

theorem trace_decode (B:PauliBasis ι κ) (A:Op ι) (x:Vec κ) :
    (Matrix.trace (A*decode B x)).re=∑ s,(x s/B.d)*coord B A s := by
  simp only [decode,Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    Complex.re_sum,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,coord,smul_eq_mul]

/-- Every positive semidefinite matrix has a genuine square factor. -/
theorem pos_factor {A:Op ι} (hA:A.PosSemidef) : ∃ B:Op ι,A=Bᴴ*B := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B,by simpa [Matrix.star_eq_conjTranspose] using hB⟩

/-- Zero overlap of positive operators forces zero matrix product. -/
theorem positive_overlap_zero {E A:Op ι} (hE:E.PosSemidef) (hA:A.PosSemidef)
    (h0:Matrix.trace (E*A)=0) : E*A=0 := by
  obtain ⟨X,hX⟩:=pos_factor hE
  obtain ⟨Y,hY⟩:=pos_factor hA
  have htrace : Matrix.trace ((X*Yᴴ)ᴴ*(X*Yᴴ))=0 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _=Matrix.trace (Y*((Xᴴ*X)*Yᴴ)):=by simp [Matrix.mul_assoc]
      _=Matrix.trace (((Xᴴ*X)*Yᴴ)*Y):=Matrix.trace_mul_comm _ _
      _=0:=by rw [hX,hY] at h0; simpa [Matrix.mul_assoc] using h0
  have hXY: X*Yᴴ=0:=Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htrace
  rw [hX,hY]
  calc
    _=Xᴴ*(X*Yᴴ)*Y:=by simp [Matrix.mul_assoc]
    _=0:=by simp [hXY]

end Generic

def Effect (e:L) : Prop := ∀x∈omegaL, 0≤dotL e x ∧ dotL e x≤1
def unitE : L := Pi.single zeroL 1

theorem dotL_single {ι:Type*} [Fintype ι] [DecidableEq ι] (i:ι) (x:Vec ι) :
    dotL (Pi.single i 1) x=x i := by
  rw [dotL_apply,Finset.sum_eq_single i]
  · simp
  · intro j hj hji; simp [Pi.single_eq_of_ne hji.symm,hji]
  · simp

theorem unitE_eval (a:L) : dotL unitE a=normL a := by
  exact dotL_single zeroL a
theorem unitE_effect : Effect unitE := by
  intro x hx; rw [unitE_eval,local_norm hx]; norm_num

theorem dotL_sub {ι:Type*} [Fintype ι] (a b x:Vec ι) :
    dotL (a-b) x=dotL a x-dotL b x := by
  simp [dotL_apply,sub_mul,Finset.sum_sub_distrib]
theorem dotL_add {ι:Type*} [Fintype ι] (a b x:Vec ι) :
    dotL (a+b) x=dotL a x+dotL b x := by
  simp [dotL_apply,add_mul,Finset.sum_add_distrib]
theorem dotL_smul {ι:Type*} [Fintype ι] (r:ℝ) (a x:Vec ι) :
    dotL (r • a) x=r*dotL a x := by
  simp [dotL_apply,Finset.mul_sum,mul_assoc]
theorem effect_complement {e:L} (he:Effect e) : Effect (unitE-e) := by
  intro x hx
  rw [dotL_sub,unitE_eval,local_norm hx]
  have hh:=he x hx
  constructor <;> linarith [hh.1,hh.2]

def coefficient (e:L) (g:Vec D) : Vec P :=
  fun r=>∑ i,e (r,i)*g i
def effMatrix (e:L) (g:Vec D) : Op Q := decode PB1 ((2:ℝ) • coefficient e g)

theorem effMatrix_sum (e:L) (g:Vec D) :
    effMatrix e g=∑ r, ((coefficient e g r:ℝ):ℂ) • pauli r := by
  unfold effMatrix decode PB1
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  simp

theorem eval_coefficient (e:L) (a:Vec P) (g:Vec D) :
    dotL e (tensor a g)=dotL (coefficient e g) a := by
  simp only [dotL_apply,coefficient,tensor,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r hr
  apply Finset.sum_congr rfl; intro i hi; ring

theorem effMatrix_eval (e:L) (g:Vec D) (u:Ket Q) :
    (Matrix.trace (proj u*effMatrix e g)).re=dotL e (tensor (qcoord u) g) := by
  rw [effMatrix,trace_decode,eval_coefficient]
  simp [PB1,coefficient,qcoord,dotL_apply]

theorem effect_matrix_pos {e:L} (he:Effect e) {g:Vec D} (hg:g∈gGen) :
    (effMatrix e g).PosSemidef := by
  apply pos_of_unit_tests (decode_herm _ _)
  intro u hu
  change 0≤(Matrix.trace (proj u*effMatrix e g)).re
  rw [effMatrix_eval]
  exact (he _ (subset_convexHull ℝ lGen ⟨_,⟨u,hu,rfl⟩,_,hg,rfl⟩)).1

def prodEval (e f:L) : AB →ₗ[ℝ] ℝ := dotL (tensor e f)

theorem prodEval_on_product (e f a b:L) :
    prodEval e f (tensor a b)=dotL e a*dotL f b := by
  change (∑ p:LI×LI,e p.1*f p.2*(a p.1*b p.2))=
    (∑ i:LI,e i*a i)*(∑ j:LI,f j*b j)
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; ring

theorem prodEval_add_left (e e' f:L) (x:AB) :
    prodEval (e+e') f x=prodEval e f x+prodEval e' f x := by
  simp [prodEval,dotL_apply,tensor,add_mul,Finset.sum_add_distrib]
theorem prodEval_add_right (e f f':L) (x:AB) :
    prodEval e (f+f') x=prodEval e f x+prodEval e f' x := by
  simp [prodEval,dotL_apply,tensor,mul_add,add_mul,Finset.sum_add_distrib]
theorem prodEval_sub_left (e e' f:L) (x:AB) :
    prodEval (e-e') f x=prodEval e f x-prodEval e' f x := by
  simp [prodEval,dotL_apply,tensor,sub_mul,Finset.sum_sub_distrib]
theorem prodEval_sub_right (e f f':L) (x:AB) :
    prodEval e (f-f') x=prodEval e f x-prodEval e f' x := by
  simp [prodEval,dotL_apply,tensor,mul_sub,sub_mul,Finset.sum_sub_distrib]
theorem prodEval_smul_left (r:ℝ) (e f:L) (x:AB) :
    prodEval (r • e) f x=r*prodEval e f x := by
  simp [prodEval,dotL_apply,tensor,Finset.mul_sum,mul_assoc]
theorem prodEval_smul_right (r:ℝ) (e f:L) (x:AB) :
    prodEval e (r • f) x=r*prodEval e f x := by
  simp [prodEval,dotL_apply,tensor,Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc]

theorem tensor_single {ι κ:Type*} [DecidableEq ι] [DecidableEq κ] (i:ι) (j:κ) :
    tensor (Pi.single i (1:ℝ)) (Pi.single j (1:ℝ))=Pi.single (i,j) 1 := by
  ext ⟨k,l⟩
  by_cases hi:k=i <;> by_cases hj:l=j <;> simp [tensor,Pi.single,hi,hj,Prod.mk.injEq]

theorem prodEval_unit (x:AB) : prodEval unitE unitE x=normAB x := by
  unfold prodEval unitE
  rw [tensor_single,dotL_single]; rfl

theorem kron_eff (e f:L) (g h:Vec D) :
    effMatrix e g ⊗ₖ effMatrix f h =
      decode PB2 ((4:ℝ) • tensor (coefficient e g) (coefficient f h)) := by
  rw [effMatrix_sum,effMatrix_sum]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    decode,PB2,pauliPair,Fintype.sum_prod_type,tensor,Pi.smul_apply,Complex.ofReal_mul]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
  simp; ring

theorem prodEval_raw (e f:L) (u:Ket QQ) (z w z' w':ℂ) :
    prodEval e f (jointWord u z w z' w')
    =(Matrix.trace (proj u*(effMatrix e (gval z w) ⊗ₖ effMatrix f (gval z' w')))).re := by
  rw [kron_eff,trace_decode]
  simp only [prodEval,dotL_apply,tensor,jointWord,PB2,coefficient,Pi.smul_apply,
    smul_eq_mul,Fintype.sum_prod_type,qqcoord]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_div_cancel_left₀ _ (show (4:ℝ)≠0 by norm_num)]
  -- Order the four independent indices as (PauliA,PauliB,diskA,diskB).
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem product_nonnegative_on_joint {e f:L} (he:Effect e) (hf:Effect f) :
    ∀x∈joint,0≤prodEval e f x := by
  intro x hx
  have hg : ∀y∈bGen,0≤prodEval e f y := by
    rintro _ ⟨u,z,w,z',w',hu,hz,hw,hz',hw',rfl⟩
    rw [prodEval_raw,proj_exp]
    exact ((effect_matrix_pos he ⟨z,w,hz,hw,rfl⟩).kronecker
      (effect_matrix_pos hf ⟨z',w',hz',hw',rfl⟩)).re_dotProduct_nonneg u
  have hm : prodEval e f x∈prodEval e f '' convexHull ℝ bGen := ⟨x,hx,rfl⟩
  rw [(prodEval e f).image_convexHull] at hm
  exact convexHull_min (by rintro _ ⟨y,hy,rfl⟩; exact hg y hy) (convex_Ici 0) hm

/-- All unrestricted omegaL product measurements have ordinary probabilities on every joint state. -/
theorem product_probability {e f:L} (he:Effect e) (hf:Effect f) {x:AB} (hx:x∈joint) :
    0≤prodEval e f x ∧ prodEval e f x≤1 := by
  refine ⟨product_nonnegative_on_joint he hf x hx,?_⟩
  have h1:=product_nonnegative_on_joint (effect_complement he) hf x hx
  have h2:=product_nonnegative_on_joint unitE_effect (effect_complement hf) x hx
  rw [prodEval_sub_left] at h1
  rw [prodEval_sub_right,prodEval_unit,joint_norm hx] at h2
  linarith

#print axioms positive_overlap_zero
#print axioms product_probability
end HybridGPT
