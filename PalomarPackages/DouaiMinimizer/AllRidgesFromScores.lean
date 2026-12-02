module
public import SortedTerminal
public import SortedShellData
@[expose] public section
namespace DouaiSharp
open Finset DouaiBarycentric DouaiStellar DouaiStar Matrix
theorem all_ridges_from_scores {m:ℕ} (hm:2≤m) (P:ReflexiveHV (Fin (m+2)))
    (exp:∀u∈P.normals,exposedAt P.normals u)
    (fullscore:∀ (u:ℕ→Fin (m+2)→ℤ) (a:ℕ→ℝ),
       (∀i≤m+2,u i∈P.normals) →
       (∀i≤m+2,0<a i) →
       (∀i<m+2,a (i+1)≤a i) →
       pref a (m+3)=1 →
       (∀j,∑ i∈range (m+3),a i*(u i j:ℝ)=0) →
       AffineIndependent ℝ (fun i:Fin (m+3)=>fun j:Fin (m+2)=>(u i j:ℝ)) →
       cut (m+1)<penalty (range (m+3)) (residue u) a →
       penalty (range (m+3)) (residue u) a-cut (m+1)≤edgeSurplus P.normals (ridgeMatrix P.normals)) :
 1-cut (m+1)≤∑i∈P.normals,∑j∈P.normals,if i=j then 0 else
        ridgeMatrix P.normals i j*(latticeLength i j:ℝ)^2:=by
  classical
  let A:=P.normals
  obtain ⟨a,unit,bal,rows,off⟩:=hv_weights_normalized P A (Subset.refl _) rfl exp
  have mass:(∑i∈A,∑j∈A,ridgeMatrix A i j)=1:=by
    rw [←unit];apply sum_congr rfl;intro i hi;exact rows i hi
  have lb:=penalty_add_surplus A (areaWeight A) (ridgeMatrix A) a off mass (hv_ridge_quadratic P A (Subset.refl _) rfl exp)
  let bound:=cut (m+1)+edgeSurplus A (ridgeMatrix A)
  have ub:penalty A parityClass (areaWeight A)≤bound:=by
    by_contra! h
    let B:ℝ:=(bound+penalty A parityClass (areaWeight A))/2
    have Bgt:bound<B:=by dsimp only [B];linarith
    have e:=penalty_extremal A parityClass (fun i j=>(i j:ℝ)) B (by
      intro b hb h1 hv hi
      exact lt_of_le_of_lt (sorted_terminal hm P exp b hb h1 hv hi fullscore) Bgt) (areaWeight A) a unit bal
    dsimp only [B] at e;linarith
  dsimp only [bound] at ub
  change _≤∑i∈A,∑j∈A,if i=j then 0 else ridgeMatrix A i j*(latticeLength i j:ℝ)^2
  linarith
#print axioms all_ridges_from_scores
end DouaiSharp
