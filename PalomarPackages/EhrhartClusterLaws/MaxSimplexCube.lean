module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section
set_option linter.unusedSimpArgs false
open Finset Matrix
namespace EhrhartCluster
abbrev ZVec (d:ℕ):=Fin d→ℤ
/-- Matrix with the chosen vertices as its columns. -/
def columns {d:ℕ}(v:Fin d→ZVec d):Matrix (Fin d) (Fin d) ℤ:=fun i j=>v j i
theorem maximal_simplex_cube {d:ℕ}(S:Finset (ZVec d)) (t:Fin d→↥S)
    (ht:(columns (fun i=>(t i).val)).det≠0):
    ∃v:Fin d→↥S,let A:=columns (fun i=>(v i).val);
    A.det≠0 ∧ ∀ x∈S,(A *ᵥ cramer A x=A.det • x) ∧
      ∀i:Fin d, |((cramer A x i:ℤ):ℝ)/(A.det:ℝ)|≤1:=by
  classical
  let size:(Fin d→↥S)→ℕ:=fun w=>(columns (fun i=>(w i).val)).det.natAbs
  obtain ⟨v,_,hm⟩:=exists_max_image (univ:Finset (Fin d→↥S)) size ⟨t,mem_univ t⟩
  let A:=columns (fun i=>(v i).val)
  have dn:A.det≠0:=by
    intro z
    have e:=hm t (mem_univ t)
    change (columns (fun i=>(t i).val)).det.natAbs≤A.det.natAbs at e
    rw [z] at e
    exact ht (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero e))
  refine ⟨v,dn,?_⟩
  intro x hx
  refine ⟨mulVec_cramer A x,?_⟩
  intro i
  let w:=Function.update v i (⟨x,hx⟩:↥S)
  have hU:A.updateCol i x=columns (fun j=>(w j).val):=by
    ext a b;by_cases e:b=i
    · subst b;simp [w,columns]
    · simp [w,columns,A,Matrix.updateCol_apply,e]
  have B:=hm w (mem_univ w)
  change (columns (fun j=>(w j).val)).det.natAbs≤A.det.natAbs at B
  rw [←hU,←cramer_apply] at B
  rw [abs_div,div_le_one (abs_pos.mpr (by exact_mod_cast dn))]
  have hZ := (Int.ofNat_le.mpr B)
  simp only [Int.natCast_natAbs] at hZ
  exact_mod_cast hZ
#print axioms maximal_simplex_cube
end EhrhartCluster
