module
public import PrincipalExpansion
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace BinaryTwoClub
open Matrix

variable {K:Type*} [CommRing K]

def minor5 (A:Matrix (Fin 5) (Fin 5) K) (i j:Fin 5) : K :=
  (A.submatrix i.succAbove j.succAbove).det

def minorTail5 (A:Matrix (Fin 5) (Fin 5) K):K :=
  (A.submatrix (fun i:Fin 3=>i.succ.succ) (fun i:Fin 3=>i.succ.succ)).det

theorem det_four (A:Matrix (Fin 4) (Fin 4) K) :
    A.det = A 0 0*(A.submatrix Fin.succ (0:Fin 4).succAbove).det
        -A 0 1*(A.submatrix Fin.succ (1:Fin 4).succAbove).det
        +A 0 2*(A.submatrix Fin.succ (2:Fin 4).succAbove).det
        -A 0 3*(A.submatrix Fin.succ (3:Fin 4).succAbove).det := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ]
  ring

theorem det_five (A:Matrix (Fin 5) (Fin 5) K) :
    A.det = A 0 0*(A.submatrix Fin.succ (0:Fin 5).succAbove).det
        -A 0 1*(A.submatrix Fin.succ (1:Fin 5).succAbove).det
        +A 0 2*(A.submatrix Fin.succ (2:Fin 5).succAbove).det
        -A 0 3*(A.submatrix Fin.succ (3:Fin 5).succAbove).det
        +A 0 4*(A.submatrix Fin.succ (4:Fin 5).succAbove).det := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 5000000 in
theorem desnanot5 (A:Matrix (Fin 5) (Fin 5) K):
    minor5 A 0 0 * minor5 A 1 1 - A.det * minorTail5 A =
      minor5 A 0 1 * minor5 A 1 0 := by
  simp only [minor5,minorTail5,det_five,det_four,det_fin_three,submatrix_apply]
  -- concretize every index before polynomial normalization
  norm_num [Fin.succAbove,Fin.succ,Fin.castSucc,Fin.castLT,Fin.lt_def]
  ring

#print axioms desnanot5
end BinaryTwoClub
