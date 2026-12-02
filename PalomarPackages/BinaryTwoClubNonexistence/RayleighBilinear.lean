module
public import RayleighDet5
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace BinaryTwoClub
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [CommRing K]

set_option maxHeartbeats 5000000 in
theorem det_bilinear (A:Matrix (Fin 5) (Fin 5) K)(x y:K):
    (diagonal ![x,y,0,0,0]+A).det = A.det +
      x*minor5 A 0 0+y*minor5 A 1 1+x*y*minorTail5 A := by
  simp only [minor5,minorTail5,det_five,det_four,det_fin_three,submatrix_apply]
  norm_num [Fin.succAbove,Fin.succ,Fin.castSucc,Fin.castLT,Fin.lt_def,diagonal_apply]
  ring

def val5 (x y z u v:K):Fin 5→K := ![x,y,z,u,v]

def tailMatrix (A:Matrix (Fin 5) (Fin 5) K)(z u v:K) :=
  diagonal (val5 0 0 z u v)+A

theorem full_det_bilinear (A:Matrix (Fin 5) (Fin 5) K)(x y z u v:K) :
    (diagonal (val5 x y z u v)+A).det =
      (tailMatrix A z u v).det+x*minor5 (tailMatrix A z u v) 0 0+
        y*minor5 (tailMatrix A z u v) 1 1+x*y*minorTail5 (tailMatrix A z u v) := by
  have h : diagonal (val5 x y z u v)+A =
      diagonal (![x,y,0,0,0]:Fin 5→K)+tailMatrix A z u v := by
    rw [tailMatrix,←add_assoc,diagonal_add]
    apply congrArg (fun d:Fin 5→K=>diagonal d+A)
    funext i
    fin_cases i <;> simp [val5]
  rw [h,det_bilinear]

theorem product_sum_det {A:Matrix (Fin 5) (Fin 5) K} (a:Fin 3→Fin 5→K)
    (h:∀S:Finset (Fin 5),principal A S=∑r:Fin 3,∏i∈S,a r i) (d:Fin 5→K) :
    (diagonal d+A).det=∑ r:Fin 3,∏i:Fin 5,(d i+a r i) := by
  rw [diagonal_add_expansion]
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro r _
  rw [show (∏i:Fin 5,(d i+a r i))=∏i:Fin 5,(a r i+d i) from by
    apply prod_congr rfl;intro i _;exact add_comm _ _]
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro S _
  exact mul_comm _ _

#print axioms det_bilinear
#print axioms product_sum_det
end BinaryTwoClub
