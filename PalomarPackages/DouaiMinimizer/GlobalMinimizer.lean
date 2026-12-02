module
public import AllRidgesFromScores
public import ShellScore
public import MonotoneActual
@[expose] public section
namespace DouaiSharp
open Finset DouaiBarycentric DouaiStellar DouaiStar Matrix
theorem all_ridges_exact_lower {m:ℕ}(hm:2≤m)(P:ReflexiveHV (Fin (m+2)))
    (exp:∀u∈P.normals,exposedAt P.normals u):
    1-cut (m+1)≤∑i∈P.normals,∑j∈P.normals,if i=j then 0 else
        ridgeMatrix P.normals i j*(latticeLength i j:ℝ)^2:=by
  apply all_ridges_from_scores hm P exp
  intro u b hu hb ho ht hbal haff win
  obtain ⟨base,high,sh,co,V⟩:=sorted_shell_data hm P u b hu hb ho ht hbal haff win
  exact shell_score hm P exp u b hu hb ho ht haff hbal base high sh co V
/-- The maximal-volume Sylvester simplex minimizes the Ehrhart variance excess
among ALL reflexive lattice polytopes of dimension m+2, when m+2≥4. -/
theorem sylvesterPoly_global_minimum {m:ℕ}(hm:2≤m)(P:ReflexiveHV (Dim m)):
    varianceExcess (sylvesterPoly m)≤varianceExcess P:=by
  obtain ⟨Q,_,_,body,strict⟩:=exists_irredundant P
  have ee:ehrhartStar P=ehrhartStar Q:=ehrhartNumerator_unique Q
    (sameBody_ehrhart P Q body.symm (ehrhartStar_spec P)) (ehrhartStar_spec Q)
  have ex:varianceExcess P=varianceExcess Q:=by unfold varianceExcess;rw [ee]
  rw [ex,exact_ridge_excess Q strict,sylvesterPoly_excess]
  have low:=all_ridges_exact_lower hm (reindexed Q) (reindexed_facetStrict Q strict)
  unfold cut pref at low
  linarith
theorem sylvesterPoly_isLeast {m:ℕ}(hm:2≤m):
    IsLeast (dimensionalValues m) (varianceExcess (sylvesterPoly m)):=by
  refine ⟨sylvester_mem_dimensional m,?_⟩
  rintro r ⟨P,rfl⟩;exact sylvesterPoly_global_minimum hm P
#print axioms all_ridges_exact_lower
#print axioms sylvesterPoly_global_minimum
#print axioms sylvesterPoly_isLeast
end DouaiSharp
