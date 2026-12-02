module
public import GlobalMinimizer
public import MonotoneComplete
@[expose] public section
namespace DouaiProblem
open Finset Set DouaiStellar DouaiStar DouaiSharp DouaiBarycentric Polynomial
/-- Denominators of the coordinate intercepts of the source's maximal-volume simplex, translated by (-1,...,-1). -/
def maxWidth (m:ℕ)(i:Fin (m+2)):ℕ:=if i.val<m+1 then K i.val+1 else 2*K (m+1)
/-- Its integral outward height-one normals, in the standard lattice. -/
noncomputable def maxNormals(m:ℕ):Finset (Fin (m+2)→ℤ):=
  insert (fun j=>(2*K (m+1):ℤ)/(maxWidth m j:ℤ))
    (univ.image (fun i j:Fin (m+2)=>if j=i then (-1:ℤ) else 0))
/-- Predicted least variance excess in dimension m+2. -/
noncomputable def sylvesterExcess(m:ℕ):ℝ:=
  (1-(∑i∈range (m+1),(1/((K i:ℝ)+1))^2)+1/(K (m+1):ℝ)^2)/((12:ℕ):ℝ)

theorem douai_conjecture_3_12_2 (m:ℕ)(hm:2≤m):
    IsLeast (inDimension (m+1)) (sylvesterExcess m) ∧
    ∃H:ℤ[X], Numerator (maxNormals m) H ∧ excess (m+2) H=sylvesterExcess m:=by
  let P:=transportPoly (dimEquiv m).symm (sylvesterPoly m)
  have f:varianceExcess (sylvesterPoly m)=sylvesterExcess m:=by rw [sylvesterPoly_excess];simp only [sylvesterExcess,term,K_eq];norm_num
  have no:P.normals=maxNormals m:=by
    change (reindexed (sylvesterPoly m)).normals=maxNormals m
    rw [sylvesterPoly_reindexed_normals]
    unfold maxNormals maxWidth
    simp only [K_eq]
    change insert ((sylvesterData m).upper) _=insert _ _
    congr 1
  constructor
  · rw [dimension_exact,dimension_succ_values,←f];exact sylvesterPoly_isLeast hm
  · refine ⟨ehrhartStar P,?_,?_⟩
    · rw [←no];exact (num_exact P _).mpr (ehrhartStar_spec P)
    · rw [excess_exact P _ (ehrhartStar_spec P),transport_excess,f]
/-- Beyond merely weak monotonicity: the precise drop between the minima
in dimensions m+2 and m+3 is the reciprocal of six times the indicated Sylvester denominator. -/
theorem leastExcess_exact_decrement (m:ℕ)(hm:2≤m):
    leastExcess (m+1)-leastExcess (m+2)=1/(6*(K (m+2):ℝ)):=by
  have E(j:ℕ)(hj:2≤j):leastExcess (j+1)=(1-cut (j+1))/12:=by
    unfold leastExcess
    rw [(douai_conjecture_3_12_2 j hj).1.csInf_eq]
    unfold sylvesterExcess cut pref term
    simp only [K_eq]
    ring
  rw [E m hm,E (m+1) (by omega),cut_succ (m+1),K_eq]
  ring
#print axioms leastExcess_exact_decrement
#print axioms douai_conjecture_3_12_2
end DouaiProblem
