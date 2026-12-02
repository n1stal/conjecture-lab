module
public import FreePolys
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.Basic
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K:Type*} [Field K] [CharZero K]

/-- Both graphs use vertices 0,1,2,3,4. The root vertex 0 has coordinate zero.
False = three triangles share 01; true = the triangle chain. -/
def edges (chain:Bool):Fin 7→Fin 5×Fin 5 :=
  if chain then ![(1,0),(2,0),(2,1),(3,1),(3,2),(4,2),(4,3)]
  else ![(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]

def factor (chain:Bool)(e:Fin 7):S K := delta (edges chain e).1 (edges chain e).2

abbrev Vectors (K:Type*) [CommRing K] := Fin 4→S K

def zv (z:Vectors K)(i:Fin 5):S K := Fin.cases 0 z i

@[simp] theorem zv_zero (z:Vectors K):zv z 0=0 := rfl
@[simp] theorem zv_succ (z:Vectors K)(i:Fin 4):zv z i.succ=z i := rfl

theorem zv_add (z w:Vectors K)(i:Fin 5):zv (z+w) i=zv z i+zv w i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · rfl
theorem zv_smul (c:S K)(z:Vectors K)(i:Fin 5):zv (c•z) i=c*zv z i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp
  · rfl

def logarithmic (chain:Bool)(z:Vectors K):Prop :=
  ∀ e:Fin 7,factor chain e ∣ zv z (edges chain e).1-zv z (edges chain e).2

def logModule (chain:Bool):Submodule (S K) (Vectors K) where
  carrier := {z|logarithmic chain z}
  zero_mem' := by
    intro e
    have hz : ∀ i:Fin 5,zv (0:Vectors K) i=0 := by intro i; induction i using Fin.cases <;> rfl
    simp [hz]
  add_mem' := by
    intro z w hz hw e
    have h := dvd_add (hz e) (hw e)
    rw [zv_add,zv_add]
    convert h using 1; ring
  smul_mem' := by
    intro c z hz e
    rw [zv_smul,zv_smul,←mul_sub]
    exact dvd_mul_of_dvd_right (hz e) c

/-- Explicit homogeneous columns of the full logarithmic derivation module. -/
def basisVec (chain:Bool):Fin 4→Vectors K :=
  if chain then
    ![![Xv 1,Xv 2,Xv 3,Xv 4],
      ![0,delta 2 0*delta 2 1,delta 2 0*delta 3 1,delta 2 0*delta 4 1],
      ![0,0,delta 3 1*delta 3 2,delta 4 2*delta 3 1],
      ![0,0,0,delta 4 2*delta 4 3]]
  else
    ![![Xv 1,Xv 2,Xv 3,Xv 4],
      ![0,delta 2 0*delta 2 1,0,0],
      ![0,0,delta 3 0*delta 3 1,0],
      ![0,0,0,delta 4 0*delta 4 1]]

def degreeVec (i:Fin 4):ℕ := if i=0 then 1 else 2

theorem factor_prime (chain:Bool)(e:Fin 7):Prime (factor (K:=K) chain e) := by
  apply delta_prime
  all_goals cases chain <;> fin_cases e <;> decide

theorem factor_not_dvd (chain:Bool)(e f:Fin 7)(h:e≠f):
    ¬factor (K:=K) chain e ∣ factor chain f := by
  apply delta_not_dvd
  all_goals cases chain <;> fin_cases e <;> fin_cases f <;> simp_all [factor,edges]

theorem basis_homogeneous (chain:Bool)(i j:Fin 4) :
    (basisVec (K:=K) chain i j).IsHomogeneous (degreeVec i) := by
  cases chain <;> fin_cases i <;> fin_cases j <;> simp [basisVec,degreeVec]
  all_goals first | exact Xv_homogeneous _ | exact (delta_homogeneous _ _).mul (delta_homogeneous _ _) | exact MvPolynomial.isHomogeneous_zero (Fin 4) K _

end
end LWWFree
