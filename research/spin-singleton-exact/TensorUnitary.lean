import PhysicalLift
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology Kronecker
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {s : Type*} [Fintype s] [DecidableEq s]

def bitsU (U : I→Q2) : Sq (I→Bool) := fun x y=>∏ i,U i (x i) (y i)

lemma bitsU_h (U : I→Q2) : (bitsU U)ᴴ=bitsU (fun i=>(U i)ᴴ) := by
  ext x y
  simp [bitsU,Matrix.conjTranspose_apply,← starRingEnd_apply,map_prod]

lemma bitsU_left (U : I→Q2) (hU : ∀ i,qubitUnitary (U i)) :
    (bitsU U)ᴴ*bitsU U=1 := by
  ext x y
  rw [Matrix.mul_apply]
  have hh (z : I→Bool) : (bitsU U)ᴴ x z*bitsU U z y =
      ∏ i,conj (U i (z i) (x i))*U i (z i) (y i) := by
    simp [bitsU_h,bitsU,Matrix.conjTranspose_apply,Finset.prod_mul_distrib]
  simp_rw [hh]
  rw [← Fintype.prod_sum (fun i (b:Bool)=>conj (U i b (x i))*U i b (y i))]
  simp_rw [qubit_inner _ (hU _) ]
  by_cases hxy:x=y
  · simp [hxy,Matrix.one_apply]
  · have he : ∃i,x i≠y i := by by_contra h;push Not at h;exact hxy (funext h)
    obtain ⟨i,hi⟩ := he
    rw [Matrix.one_apply,ite_eq_right hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma bitsU_right (U : I→Q2) (hU : ∀ i,qubitUnitary (U i)) :
    bitsU U*(bitsU U)ᴴ=1 := by
  have ht := bitsU_left (fun i=>(U i)ᴴ) (fun i=>by
    unfold qubitUnitary
    simp only [Matrix.conjTranspose_conjTranspose]
    exact ⟨(hU i).2,(hU i).1⟩)
  rw [← bitsU_h] at ht
  simpa using ht

def tensorU (U : I→Q2) : Sq ((I→Bool)×s) :=
  bitsU U ⊗ₖ (1:Sq s)

lemma tensorU_left (U : I→Q2) (hU : ∀i,qubitUnitary (U i)) :
    (tensorU (s:=s) U)ᴴ*tensorU U=1 := by
  unfold tensorU
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,one_mul,bitsU_left U hU,Matrix.one_kronecker_one]

lemma tensorU_right (U : I→Q2) (hU : ∀i,qubitUnitary (U i)) :
    tensorU (s:=s) U*(tensorU U)ᴴ=1 := by
  unfold tensorU
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,one_mul,bitsU_right U hU,Matrix.one_kronecker_one]

variable {n : ℕ}

def splitPhys (i : Fin n) : Phys n s ≃ Bool×(RestBits i×s) where
  toFun x := (x.1 i,(cutBits i x.1,x.2))
  invFun y := (joinBits i y.1 y.2.1,y.2.2)
  left_inv x := by
    change (joinBits i (x.1 i) (cutBits i x.1),x.2)=x
    apply Prod.ext
    · exact (splitBits i).left_inv x.1
    · rfl
  right_inv y := by simp

lemma lift_eq_kron (i : Fin n) (Q : Q2) (A : Sq (RestBits i×s)) :
    liftPort i Q A=(Q⊗ₖ A).submatrix (splitPhys i) (splitPhys i) := rfl

lemma liftPort_H (i : Fin n) (Q : Q2) (A : Sq (RestBits i×s)) :
    (liftPort i Q A)ᴴ=liftPort i Qᴴ Aᴴ := by
  simp only [lift_eq_kron,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker]

lemma liftPort_mul (i : Fin n) (Q R : Q2) (A B : Sq (RestBits i×s)) :
    liftPort i Q A*liftPort i R B=liftPort i (Q*R) (A*B) := by
  simp only [lift_eq_kron,Matrix.submatrix_mul_equiv,Matrix.mul_kronecker_mul]

lemma tensorU_split (U : Fin n→Q2) (i : Fin n) :
    tensorU (s:=s) U=liftPort i (U i) (tensorU (fun j : RestIndex i=>U j.val)) := by
  ext x y
  change (∏ j : Fin n,U j (x.1 j) (y.1 j))*((1:Sq s) x.2 y.2) =
    U i (x.1 i) (y.1 i)*((∏ j : RestIndex i,U j.val (x.1 j.val) (y.1 j.val))*((1:Sq s) x.2 y.2))
  rw [← Finset.mul_prod_erase Finset.univ (fun j=>U j (x.1 j) (y.1 j)) (Finset.mem_univ i)]
  rw [Finset.prod_subtype (p:=fun j:Fin n=>j≠i) _ (fun j=>by simp)]
  ring

lemma tensorU_covariant (U : Fin n→Q2) (i : Fin n) (Q : Q2) (τ : Sq (RestBits i×s)) :
    (tensorU (s:=s) U)ᴴ*liftPort i Q τ*tensorU U =
      liftPort i ((U i)ᴴ*Q*U i)
        ((tensorU (s:=s) (fun j : RestIndex i=>U j.val))ᴴ*τ*
          tensorU (fun j : RestIndex i=>U j.val)) := by
  rw [tensorU_split U i,liftPort_H,liftPort_mul,liftPort_mul]

#print axioms tensorU_left
#print axioms tensorU_covariant
end
end SpinEntropy
