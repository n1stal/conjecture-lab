module
public import FMPPolyExterior
@[expose] public section
namespace FMPPolyExterior
open Polynomial FMPExterior FMPPolyRing
open scoped BigOperators Polynomial
noncomputable section

/-- Select only the top-degree alternating determinant functional. -/
def detFamily (n k:ℕ) : (Vec n) [⋀^Fin k]→ₗ[ℚ] ℚ := by
  by_cases h:k=n
  · subst k
    exact Matrix.detRowAlternating
  · exact 0

def detLift (n:ℕ) : Ext n→ₗ[ℚ]ℚ :=
  ExteriorAlgebra.liftAlternating (detFamily n)

/-- Determinant of the matrix whose rows are the chosen vectors (transpose of the column matrix). -/
def listDet (n:ℕ) (vs:List (Vec n)) : ℚ :=
  Matrix.det (fun i j:Fin n => vs[i.val]! j)

theorem det_prod {n:ℕ} (vs:List (Vec n)) (h:vs.length=n) :
    detLift n ((vs.map wedge).prod)=listDet n vs := by
  let v : Fin n→Vec n:=fun i=>vs[i.val]!
  have hfn : List.ofFn v=vs := by
    apply List.ext_getElem
    · simpa using h.symm
    intro i hi hj
    rw [List.getElem_ofFn]
    change vs[i]! = vs[i]
    exact getElem!_pos vs i hj
  calc
    _=detLift n ((List.ofFn fun i=>wedge (v i)).prod) := by
      have hh:=congrArg (List.map wedge) hfn
      rw [List.map_ofFn] at hh
      rw [←hh]
      rfl
    _=detLift n (ExteriorAlgebra.ιMulti ℚ n v) := by rw [ExteriorAlgebra.ιMulti_apply]; rfl
    _=detFamily n n v := ExteriorAlgebra.liftAlternating_apply_ιMulti _ _
    _=listDet n vs := by
      unfold detFamily
      rw [dite_eq_left rfl]
      rfl

def mixedDetSum (n:ℕ) (fixed free:List (Vec n)) (q:ℕ) : ℚ :=
  ((chooseColumns free q).map (fun ws=>listDet n (fixed++ws))).sum

theorem det_mixed {n:ℕ} (fixed free:List (Vec n)) (q:ℕ)
    (hlen:fixed.length+q=n) :
    detLift n ((fixed.map wedge).prod*orderedCoeff (free.map wedge) q)=
      mixedDetSum n fixed free q := by
  rw [orderedCoeff_choose,list_sum_left_mul,map_list_sum]
  unfold mixedDetSum
  congr 1
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro ws hw
  rw [←List.prod_append,←List.map_append]
  have hq:=choose_length hw
  exact det_prod _ (by simp [hq,hlen])

#print axioms det_prod
#print axioms det_mixed
end
end FMPPolyExterior
