module
public import RayleighBilinear
public import GridObstruction
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace BinaryTwoClub
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [Field K]

def crossEval (A:Matrix (Fin 5) (Fin 5) K) (b:Bool) (d:Fin 3→K):K :=
  if b then minor5 (tailMatrix A (d 0) (d 1) (d 2)) 0 1
  else minor5 (tailMatrix A (d 0) (d 1) (d 2)) 1 0

set_option maxHeartbeats 5000000 in
theorem cross_affine (A:Matrix (Fin 5) (Fin 5) K) (b:Bool) (i:Fin 3)
    (d:Fin 3→K) (x y p q:K) (h:p+q=1):
    crossEval A b (Function.update d i (p*x+q*y))=
      p*crossEval A b (Function.update d i x)+
      q*crossEval A b (Function.update d i y) := by
  have hq:q=1-p := by
    calc
      q=(p+q)-p := by ring
      _=1-p := by rw [h]
  rw [hq]
  cases b <;> fin_cases i <;>
    simp only [crossEval,Bool.false_eq_true,ite_false,ite_true,tailMatrix,
      minor5,det_four,det_fin_three,submatrix_apply] <;>
    norm_num [Fin.succAbove,Fin.succ,Fin.castSucc,Fin.castLT,Fin.lt_def,diagonal_apply,val5,Function.update] <;>
    ring

def gridValues (a:Fin 3→Fin 5→K) (i j k:Fin 3):Fin 3→K :=
  ![a i 2,a j 3,a k 4]

def gridCross (A:Matrix (Fin 5) (Fin 5) K) (a:Fin 3→Fin 5→K) (b:Bool)
    (i j k:Fin 3):K :=
  crossEval A b (gridValues a i j k)

def interpA (a:Fin 3→Fin 5→K) (i:Fin 3):K :=
  let j:Fin 5 := i.succ.succ
  (a 2 j-a 1 j)/(a 0 j-a 1 j)

def interpB (a:Fin 3→Fin 5→K) (i:Fin 3):K :=
  let j:Fin 5 := i.succ.succ
  (a 0 j-a 2 j)/(a 0 j-a 1 j)

theorem interp_nonzero (a:Fin 3→Fin 5→K) (ha:∀i,Function.Injective (fun r=>a r i))
    (i:Fin 3):interpA a i≠0 ∧ interpB a i≠0 := by
  have hne (r s:Fin 3) (h:r≠s):a r i.succ.succ-a s i.succ.succ≠0 :=
    sub_ne_zero.mpr fun hz=>h (ha _ hz)
  unfold interpA interpB
  exact ⟨div_ne_zero (hne _ _ (by decide)) (hne _ _ (by decide)),
    div_ne_zero (hne _ _ (by decide)) (hne _ _ (by decide))⟩

theorem interp_spec (a:Fin 3→Fin 5→K) (ha:∀i,Function.Injective (fun r=>a r i))
    (i:Fin 3):
    interpA a i+interpB a i=1 ∧
    interpA a i*a 0 i.succ.succ+interpB a i*a 1 i.succ.succ=a 2 i.succ.succ := by
  have hn:a 0 i.succ.succ-a 1 i.succ.succ≠0 :=
    sub_ne_zero.mpr fun hz=>(by decide:(0:Fin 3)≠1) (ha _ hz)
  constructor <;> unfold interpA interpB <;> field_simp <;> ring

theorem gridCross_affine (A:Matrix (Fin 5) (Fin 5) K) (a:Fin 3→Fin 5→K) (b:Bool)
    (ha:∀i,Function.Injective (fun r=>a r i)) :
    GridAffine (gridCross A a b) (interpA a) (interpB a) := by
  constructor
  · intro j k
    have hs:=interp_spec a ha 0
    have hh:=cross_affine A b 0 (gridValues a 0 j k) (a 0 2) (a 1 2) (interpA a 0) (interpB a 0) hs.1
    have he : interpA a 0*a 0 2+interpB a 0*a 1 2=a 2 2 := hs.2
    rw [he] at hh
    have hu (i:Fin 3): Function.update (gridValues a 0 j k) 0 (a i 2)=gridValues a i j k := by
      funext t; fin_cases t <;> simp [gridValues,Function.update]
    simp_rw [hu] at hh
    exact hh
  · intro i k
    have hs:=interp_spec a ha 1
    have hh:=cross_affine A b 1 (gridValues a i 0 k) (a 0 3) (a 1 3) (interpA a 1) (interpB a 1) hs.1
    have he : interpA a 1*a 0 3+interpB a 1*a 1 3=a 2 3 := hs.2
    rw [he] at hh
    have hu (j:Fin 3): Function.update (gridValues a i 0 k) 1 (a j 3)=gridValues a i j k := by
      funext t; fin_cases t <;> simp [gridValues,Function.update]
    simp_rw [hu] at hh
    exact hh
  · intro i j
    have hs:=interp_spec a ha 2
    have hh:=cross_affine A b 2 (gridValues a i j 0) (a 0 4) (a 1 4) (interpA a 2) (interpB a 2) hs.1
    have he : interpA a 2*a 0 4+interpB a 2*a 1 4=a 2 4 := hs.2
    rw [he] at hh
    have hu (k:Fin 3): Function.update (gridValues a i j 0) 2 (a k 4)=gridValues a i j k := by
      funext t; fin_cases t <;> simp [gridValues,Function.update]
    simp_rw [hu] at hh
    exact hh

end BinaryTwoClub
