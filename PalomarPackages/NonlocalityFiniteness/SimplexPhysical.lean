module
public import Mathlib.Algebra.BigOperators.Field
public import SimplexGeometry
public import MESBorn
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix
open FiniteQuantumNoUnit (diagonalKet diagBorn diagKet_norm diagBorn_contract)
namespace SimplexQuantum
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {n:ℕ}

lemma norm_den_pos (n:ℕ) : 0<(n:ℝ)+1 := by positivity
lemma dim_card (n:ℕ) : Fintype.card (Coord n)=2*n := by simp [Coord,Fintype.card_prod]
lemma dim_pos (hn:0<n) : 0<(Fintype.card (Coord n):ℝ) := by rw [dim_card]; positivity

/-- Literal rank-one projector on the real/complex 2n-dimensional
space; the squared norm of every representative vector is n+1. -/
def projectorReal (r:Ray n) : Matrix (Coord n) (Coord n) ℝ :=
  fun i j=>rayVector r i*rayVector r j/((n:ℝ)+1)

def projector (r:Ray n) : Matrix (Coord n) (Coord n) ℂ :=
  fun i j=>(projectorReal r i j:ℂ)

theorem projectorReal_idem (hn:0<n)(r:Ray n) :
    projectorReal r * projectorReal r=projectorReal r := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z:Coord n,(rayVector r i*rayVector r j/((n:ℝ)+1)^2)*
        (rayVector r z*rayVector r z) := by
      apply Finset.sum_congr rfl
      intro z hz; unfold projectorReal; field_simp [ne_of_gt (norm_den_pos n)] <;> ring
    _ = (rayVector r i*rayVector r j/((n:ℝ)+1)^2)*
          rdot (rayVector r) (rayVector r) := by
      rw [rdot,Finset.mul_sum]
    _ = projectorReal r i j := by
      rw [ray_norm hn]
      unfold projectorReal
      field_simp [ne_of_gt (norm_den_pos n)] <;> ring

theorem projector_idem (hn:0<n)(r:Ray n) : projector r*projector r=projector r := by
  ext i j
  have h := congrArg (fun A:Matrix (Coord n) (Coord n) ℝ=>(A i j:ℂ))
    (projectorReal_idem hn r)
  simpa [projector,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul] using h

theorem projector_herm (r:Ray n) : (projector r)ᴴ=projector r := by
  ext i j
  simp [projector,projectorReal,Matrix.conjTranspose_apply,Complex.star_def,mul_comm]

theorem projector_trace (hn:0<n)(r:Ray n) :
    ∑ i:Coord n,projectorReal r i i=1 := by
  unfold projectorReal
  rw [←Finset.sum_div,←rdot,ray_norm hn,div_self (ne_of_gt (norm_den_pos n))]

def PVM (g:Context n)(a:Coord n) : Matrix (Coord n) (Coord n) ℂ :=
  projector (basisLabel g a)

theorem PVM_complete_real (hn:0<n)(g:Context n)(i j:Coord n) :
    (∑ b:Coord n,projectorReal (basisLabel g b) i j)=if i=j then 1 else 0 := by
  let A : Matrix (Coord n) (Coord n) ℝ := fun a z=>rayVector (basisLabel g a) z
  let B : Matrix (Coord n) (Coord n) ℝ := fun z a=>rayVector (basisLabel g a) z/((n:ℝ)+1)
  have hAB : A*B=1 := by
    ext u v
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ z:Coord n,rayVector (basisLabel g u) z*
      (rayVector (basisLabel g v) z/((n:ℝ)+1)))=_
    simp_rw [←mul_div_assoc]
    rw [←Finset.sum_div,←rdot,basis_orth hn]
    by_cases h:u=v <;> simp [h,ne_of_gt (norm_den_pos n)]
  have hBA : B*A=1 := mul_eq_one_comm.mp hAB
  have h := congrArg (fun C:Matrix (Coord n) (Coord n) ℝ=>C i j) hBA
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  change (∑ b:Coord n,(rayVector (basisLabel g b) i/((n:ℝ)+1))*
    rayVector (basisLabel g b) j) = _ at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro b hb
  unfold projectorReal
  ring

theorem PVM_complete (hn:0<n)(g:Context n) : (∑ b:Coord n,PVM g b)=1 := by
  ext i j
  have h := congrArg (fun t:ℝ=>(t:ℂ)) (PVM_complete_real hn g i j)
  by_cases he:i=j <;> simpa [PVM,projector,Matrix.sum_apply,Matrix.one_apply,
    he,Complex.ofReal_sum] using h

theorem PVM_idem (hn:0<n)(g:Context n)(a:Coord n) : PVM g a*PVM g a=PVM g a :=
  projector_idem hn _

theorem PVM_herm (g:Context n)(a:Coord n) : (PVM g a)ᴴ=PVM g a :=
  projector_herm _

/-- The physical normalized maximally entangled state is the diagonal
ket of all-one amplitudes divided by its norm. The raw Born definition
performs exactly that normalization through the squared norm. -/
def target (g h:Context n)(a b:Coord n) : ℝ :=
  diagBorn (fun _ : Coord n=>1) (PVM g a) (PVM h b)

theorem target_ket_norm (n:ℕ) :
    (∑ i:Coord n,∑ j:Coord n,Complex.normSq
      (diagonalKet (fun _ : Coord n=>1) i j))=(2*n:ℕ) := by
  rw [diagKet_norm]
  simp [Finset.sum_const,nsmul_eq_mul,dim_card]

theorem target_contract (g h:Context n)(a b:Coord n) :
    target g h a b=
      (∑ i:Coord n,∑ j:Coord n,
        projectorReal (basisLabel g a) i j*projectorReal (basisLabel h b) i j)/
        (Fintype.card (Coord n):ℝ) := by
  rw [target,diagBorn_contract]
  simp only [Complex.ofReal_one,one_mul,mul_one,one_pow,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  unfold PVM projector
  simp_rw [←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.ofReal_re] <;> rfl

theorem projector_inner (u v:Ray n) :
    (∑ i:Coord n,∑ j:Coord n,projectorReal u i j*projectorReal v i j)=
      (rdot (rayVector u) (rayVector v))^2/((n:ℝ)+1)^2 := by
  unfold rdot
  calc
    _ = ∑ i:Coord n,∑ j:Coord n,
        (rayVector u i*rayVector v i)*(rayVector u j*rayVector v j)/
          ((n:ℝ)+1)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      unfold projectorReal
      field_simp [ne_of_gt (norm_den_pos n)] <;> ring
    _ = _ := by
      simp_rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
      rw [pow_two]
      ring

theorem target_formula (g h:Context n)(a b:Coord n) :
    target g h a b=
      (rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b)))^2/
       (((n:ℝ)+1)^2*(Fintype.card (Coord n):ℝ)) := by
  rw [target_contract,projector_inner,div_div]

theorem target_nonneg (g h:Context n)(a b:Coord n) : 0≤target g h a b := by
  rw [target_formula]
  positivity

theorem target_zero (g h:Context n)(a b:Coord n)
    (ho:rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0) :
    target g h a b=0 := by
  rw [target_formula,ho]; simp

theorem target_left (hn:0<n)(g h:Context n)(a:Coord n) :
    ∑ b:Coord n,target g h a b=1/(Fintype.card (Coord n):ℝ) := by
  simp_rw [target_contract]
  rw [←Finset.sum_div]
  congr 1
  calc
    _ = ∑ i:Coord n,∑ j:Coord n,projectorReal (basisLabel g a) i j*
        (∑ b:Coord n,projectorReal (basisLabel h b) i j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
    _ = ∑ i:Coord n,projectorReal (basisLabel g a) i i := by
      simp_rw [PVM_complete_real hn h]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hne; simp [Ne.symm hne]
      · simp
    _ = 1 := projector_trace hn _

theorem target_symm (g h:Context n)(a b:Coord n) : target g h a b=target h g b a := by
  rw [target_formula,target_formula,rdot_comm]

theorem target_right (hn:0<n)(g h:Context n)(b:Coord n) :
    ∑ a:Coord n,target g h a b=1/(Fintype.card (Coord n):ℝ) := by
  calc
    _ = ∑ a:Coord n,target h g b a := by
      apply Finset.sum_congr rfl
      intro a ha; exact target_symm g h a b
    _ = _ := target_left hn h g b

theorem target_norm (hn:0<n)(g h:Context n) :
    ∑ a:Coord n,∑ b:Coord n,target g h a b=1 := by
  simp_rw [target_left hn]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [ne_of_gt (dim_pos hn)]

#print axioms PVM_complete
#print axioms target_ket_norm
#print axioms target_formula
#print axioms target_norm
end SimplexQuantum
