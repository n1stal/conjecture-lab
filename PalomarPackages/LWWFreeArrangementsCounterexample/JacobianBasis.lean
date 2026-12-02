module
public import JacobianCore
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K:Type*} [Field K] [CharZero K]

def basisQuot (chain:Bool):Fin 4→Fin 7→S K :=
  if chain then
    ![![1,1,1,1,1,1,1],
      ![0,delta 2 1,Xv 2,Xv 2,Xv 2,Xv 2,Xv 2],
      ![0,0,0,delta 3 2,delta 3 1,delta 3 1,delta 3 1],
      ![0,0,0,0,0,delta 4 3,delta 4 2]]
  else
    ![![1,1,1,1,1,1,1],
      ![0,delta 2 1,Xv 2,0,0,0,0],
      ![0,0,0,delta 3 1,Xv 3,0,0],
      ![0,0,0,0,0,delta 4 1,Xv 4]]

theorem basis_quot_identity (chain:Bool)(i:Fin 4)(e:Fin 7):
    derive (basisVec (K:=K) chain i) (factor chain e)=basisQuot chain i e*factor chain e := by
  rw [derive_factor]
  cases chain <;> fin_cases i <;> fin_cases e <;> simp [basisVec,basisQuot,factor,edges,delta]
  all_goals ring

def logCoeff (chain:Bool)(i:Fin 4):S K:=∑ e:Fin 7,basisQuot chain i e

theorem jacobian_basis (chain:Bool)(i:Fin 4):
    jacobianMap chain (basisVec (K:=K) chain i)=logCoeff chain i*Q chain :=
  derive_product_quot _ _ _ _ (fun e _=>basis_quot_identity chain i e)

theorem logCoeff_euler (chain:Bool):logCoeff (K:=K) chain 0=7 := by
  unfold logCoeff
  rw [show (basisQuot (K:=K) chain 0)=(fun _:Fin 7=>1) by cases chain <;> funext e <;> fin_cases e <;> rfl]
  norm_num

theorem logCoeff_homogeneous (chain:Bool)(i:Fin 3):(logCoeff (K:=K) chain i.succ).IsHomogeneous 1 := by
  unfold logCoeff
  apply MvPolynomial.IsHomogeneous.sum
  intro e _
  cases chain <;> fin_cases i <;> fin_cases e <;> simp [basisQuot]
  all_goals first | exact delta_homogeneous _ _ | exact Xv_homogeneous _ | exact MvPolynomial.isHomogeneous_zero (Fin 4) K 1

def divideSeven (p:S K):S K:=C ((7:K)⁻¹)*p

theorem divideSeven_identity (p:S K):divideSeven p*7=p := by
  have hu : C ((7:K)⁻¹)*(7:S K)=1 := by
    rw [show (7:S K)=C (7:K) from (map_ofNat MvPolynomial.C 7).symm,←map_mul]
    rw [inv_mul_cancel₀ (by norm_num : (7:K)≠0),map_one]
  unfold divideSeven
  calc
    _ = p*(C ((7:K)⁻¹)*(7:S K)) := by ring
    _ = p := by rw [hu,mul_one]

theorem seven_ne_zero : (7:S K)≠0:=by exact_mod_cast (show (7:K)≠0 by norm_num)

def syzygyVec (chain:Bool)(i:Fin 3):Vectors K :=
  basisVec (K:=K) chain i.succ-divideSeven (logCoeff (K:=K) chain i.succ)•basisVec (K:=K) chain 0

theorem syzygy_in_ker (chain:Bool)(i:Fin 3):jacobianMap chain (syzygyVec (K:=K) chain i)=0 := by
  rw [syzygyVec,map_sub,map_smul,jacobian_basis,jacobian_basis,logCoeff_euler]
  change logCoeff chain i.succ*Q chain-divideSeven (logCoeff chain i.succ)*(7*Q chain)=0
  rw [←mul_assoc,divideSeven_identity,sub_self]

theorem syzygy_homogeneous (chain:Bool)(i:Fin 3)(j:Fin 4):(syzygyVec (K:=K) chain i j).IsHomogeneous 2 := by
  change (basisVec (K:=K) chain i.succ j-divideSeven (logCoeff (K:=K) chain i.succ)*basisVec (K:=K) chain 0 j).IsHomogeneous 2
  apply IsHomogeneous.sub
  · have h:=basis_homogeneous (K:=K) chain i.succ j
    simpa [degreeVec] using h
  · have h1: (divideSeven (logCoeff (K:=K) chain i.succ)).IsHomogeneous 1 :=
      (logCoeff_homogeneous chain i).C_mul _
    have h2: (basisVec (K:=K) chain 0 j).IsHomogeneous 1 := by simpa [degreeVec] using basis_homogeneous (K:=K) chain 0 j
    exact h1.mul h2

end
end LWWFree
