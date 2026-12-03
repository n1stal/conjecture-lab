module
public import F12Dynamics
@[expose] public section
noncomputable section
open scoped BigOperators Matrix Kronecker
open Matrix
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 5000000

def bellKet : Ket QQ := fun i=>if i.1=i.2 then (rr:ℂ) else 0

/-- Literal two-qubit unitary rotation in span{|00>,|11>}, leaving |01>,|10>
fixed, whose action on |00> produces the Bell vector. -/
def entU : Op QQ := fun i j=>
  if i=(0,0) then
    if j=(0,0) then (rr:ℂ) else if j=(1,1) then -(rr:ℂ) else 0
  else if i=(1,1) then
    if j=(0,0) ∨ j=(1,1) then (rr:ℂ) else 0
  else if i=j then 1 else 0

theorem entU_unitary : Unitary entU := by
  constructor <;> ext ⟨i,j⟩ ⟨k,l⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    simp [entU,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
      Complex.star_def,Prod.mk.injEq] <;> nlinarith [rr_sq]

theorem entU_bell : entU*ᵥktensor ketZp ketZp=bellKet := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
  simp [entU,bellKet,ktensor,ketZp,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Fin.sum_univ_two,Prod.mk.injEq]

theorem bell_unit : UnitKet bellKet := by
  rw [←entU_bell]
  exact unitary_mulVec_unit entU_unitary (ktensor_unit ketZp_unit ketZp_unit)

def bellCoord (p:PP) := qqcoord bellKet p

theorem bell_00 : bellCoord (0,0)=1 := qqcoord_zero bellKet |>.trans bell_unit
theorem bell_xx : bellCoord (1,1)=1 := by
  simp [bellCoord,qqcoord,coord,PB2,pauliPair,pauli,proj,Matrix.trace,Matrix.mul_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_two,bellKet,Complex.star_def,
    Complex.mul_re,Complex.mul_im]
  nlinarith [rr_sq]
theorem bell_yy : bellCoord (2,2) = -1 := by
  simp [bellCoord,qqcoord,coord,PB2,pauliPair,pauli,proj,Matrix.trace,Matrix.mul_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_two,bellKet,Complex.star_def,
    Complex.mul_re,Complex.mul_im]
  nlinarith [rr_sq]
theorem bell_zz : bellCoord (3,3)=1 := by
  simp [bellCoord,qqcoord,coord,PB2,pauliPair,pauli,proj,Matrix.trace,Matrix.mul_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_two,bellKet,Complex.star_def,
    Complex.mul_re,Complex.mul_im]
  nlinarith [rr_sq]
theorem bell_z0 : bellCoord (3,0)=0 := by
  simp [bellCoord,qqcoord,coord,PB2,pauliPair,pauli,proj,Matrix.trace,Matrix.mul_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_two,bellKet,Complex.star_def,
    Complex.mul_re,Complex.mul_im]

theorem bell_0z : bellCoord (0,3)=0 := by
  simp [bellCoord,qqcoord,coord,PB2,pauliPair,pauli,proj,Matrix.trace,Matrix.mul_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_two,bellKet,Complex.star_def,
    Complex.mul_re,Complex.mul_im]

def init : L := tensor (qcoord ketZp) (gval 1 1)
def entangled : AB := jointWord bellKet 1 1 1 1
def entangleMap : AB→ₗ[ℝ]AB := bMap entU 1 1 1 1

theorem init_gen : init∈lGen :=
  ⟨_,⟨ketZp,ketZp_unit,rfl⟩,_,⟨1,1,circle_one,circle_one,rfl⟩,rfl⟩
theorem init_pure : init∈omegaL.extremePoints ℝ := local_pure.symm ▸ init_gen
theorem entangled_joint : entangled∈joint :=
  subset_convexHull ℝ _ ⟨bellKet,1,1,1,1,bell_unit,circle_one,circle_one,circle_one,circle_one,rfl⟩
theorem entangle_allowed : AllowedJoint entangleMap :=
  bMap_allowed _ entU_unitary _ _ _ _ circle_one circle_one circle_one circle_one
theorem entangle_maps : entangleMap (tensor init init)=entangled := by
  unfold init entangleMap entangled
  rw [tensor_word_eq,bMap_gen,entU_bell]
  simp

def bellWitness : AB→ₗ[ℝ]ℝ :=
  singleL ((1,0),(1,0))-singleL ((2,0),(2,0))+singleL ((3,0),(3,0))

theorem witness_gen_bound {a b:L} (ha:a∈lGen) (hb:b∈lGen) :
    bellWitness (tensor a b)≤1 := by
  rcases ha with ⟨q,hq,g,hg,rfl⟩
  rcases hb with ⟨q',hq',g',hg',rfl⟩
  simp [bellWitness,tensor,gGen_norm hg,gGen_norm hg']
  nlinarith [norm_qspatial hq,norm_qspatial hq',
    sq_nonneg (q 1-q' 1),sq_nonneg (q 2+q' 2),sq_nonneg (q 3-q' 3)]

def separable : Set AB := convexHull ℝ (products omegaL omegaL)

/-- Bell correlation witness for all separable GPT states, including mixtures
of arbitrary local mixed states. -/
theorem witness_separable (x:AB) (hx:x∈separable) : bellWitness x≤1 := by
  have hmono : products omegaL omegaL⊆convexHull ℝ (products lGen lGen) := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact tensor_hull ha hb
  have hx' : x∈convexHull ℝ (products lGen lGen) :=
    convexHull_min hmono (convex_convexHull ℝ _) hx
  have hm : bellWitness x∈bellWitness '' convexHull ℝ (products lGen lGen) := ⟨x,hx',rfl⟩
  rw [bellWitness.image_convexHull] at hm
  exact convexHull_min (by
    rintro _ ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact witness_gen_bound ha hb) (convex_Iic 1) hm

theorem witness_entangled : bellWitness entangled=3 := by
  simp [bellWitness,entangled,jointWord]
  change bellCoord (1,1)-bellCoord (2,2)+bellCoord (3,3)=3
  rw [bell_xx,bell_yy,bell_zz]
  norm_num

theorem entangled_not_separable : entangled∉separable := by
  intro h
  have hb:=witness_separable entangled h
  rw [witness_entangled] at hb
  norm_num at hb

theorem entangled_coefficients :
  entangled (zeroL,zeroL)=1 ∧ entangled ((3,0),(3,0))=1 ∧
  entangled ((3,0),zeroL)=0 ∧ entangled (zeroL,(3,0))=0 := by
  simp [entangled,jointWord,zeroL]
  change bellCoord (0,0)=1 ∧ bellCoord (3,3)=1 ∧ bellCoord (3,0)=0 ∧ bellCoord (0,3)=0
  rw [bell_00,bell_zz,bell_z0,bell_0z]
  simp

/-- The entangled image is not even a raw simple tensor, irrespective of
whether its two proposed factors are states. -/
theorem entangled_not_tensor (a b:L) : entangled≠tensor a b := by
  intro h
  obtain ⟨h00,hzz,hz0,h0z⟩:=entangled_coefficients
  rw [h] at h00 hzz hz0 h0z
  simp only [tensor] at h00 hzz hz0 h0z
  have h := congrArg₂ (·*·) hzz h00
  rw [show (1:ℝ)*1=1 by norm_num] at h
  have h' := congrArg₂ (·*·) hz0 h0z
  rw [show (0:ℝ)*0=0 by norm_num] at h'
  nlinarith [show a (3,0)*b (3,0)*(a zeroL*b zeroL)=
    a (3,0)*b zeroL*(a zeroL*b (3,0)) by ring]

def swapAB : AB→ₗ[ℝ]AB where
  toFun x := fun p=>x (p.2,p.1)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem swap_tensor (a b:L) : swapAB (tensor a b)=tensor b a := by
  ext ⟨i,j⟩; simp [swapAB,tensor,mul_comm]

theorem entangle_not_product (A B:L→ₗ[ℝ]L) : entangleMap≠tenMap A B := by
  intro h
  have hh:=congrArg (fun T:AB→ₗ[ℝ]AB=>T (tensor init init)) h
  rw [entangle_maps,tenMap_tensor] at hh
  exact entangled_not_tensor _ _ hh

theorem entangle_not_swap_product (A B:L→ₗ[ℝ]L) :
    entangleMap≠(tenMap A B).comp swapAB ∧ entangleMap≠swapAB.comp (tenMap A B) := by
  constructor <;> intro h <;>
    have hh:=congrArg (fun T:AB→ₗ[ℝ]AB=>T (tensor init init)) h
  · simp only [LinearMap.comp_apply,swap_tensor,tenMap_tensor,entangle_maps] at hh
    exact entangled_not_tensor _ _ hh
  · simp only [LinearMap.comp_apply,swap_tensor,tenMap_tensor,entangle_maps] at hh
    exact entangled_not_tensor _ _ hh

#print axioms entangled_not_separable
#print axioms entangle_not_swap_product
end HybridGPT
