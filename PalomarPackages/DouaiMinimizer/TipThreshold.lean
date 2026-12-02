module
public import RidgeQuantFinal
public import RidgeSurplus
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
theorem single_ridge_threshold {m:ℕ}(P:ReflexiveHV (Fin (m+2)))(exp:∀u∈P.normals,exposedAt P.normals u)
    (u w:Fin (m+2)→ℤ)(hu:u∈P.normals)(hw:w∈P.normals)(hlen:2≤latticeLength u w)
    (v:Fin (m+1)→Fin (m+2)→ℤ)(hv:∀i,v i∈P.vertices)
    (fu:∀i,dotProduct u (v i)=1)(fw:∀i,dotProduct w (v i)=1)(indep:AffineIndependent ℝ (fun i=>castVec (v i)))
    (H:ℝ)(hH:0<H)(hV:((m+2).factorial:ℝ)*HVolume P.normals (fun _=>1)≤2*H^2):
    1/H^2≤edgeSurplus P.normals (ridgeMatrix P.normals) ∧
    (3≤latticeLength u w→2/H^2≤edgeSurplus P.normals (ridgeMatrix P.normals)):=by
  let A:=P.normals
  let V:=((m+2).factorial:ℝ)*HVolume A (fun _=>1)
  have vp:0<V:=mul_pos (by positivity) (volume_base_pos A (hv_compact P))
  have ne:u≠w:=by
    rintro rfl;have hz:latticeLength u u=0:=by apply gcd_eq_zero_iff.mpr;intro j _;simp
    rw [hz] at hlen;omega
  have hr:=ridgeMatrix_lattice_lower P A (Subset.refl _) rfl exp hu hw ne v hv fu fw indep
  have hnorm:1≤ridgeMatrix A u w*(latticeLength u w:ℝ)*V:=by simpa [V,mul_assoc] using hr
  obtain ⟨_,_,_,_,hm⟩:=hv_weights_normalized P A (Subset.refl _) rfl exp
  have sym:ridgeMatrix A u w=ridgeMatrix A w u:=by
    unfold ridgeMatrix;rw [hessian_symmetric P A (Subset.refl _) rfl exp hu hw]
  have hs:=edgeSurplus_pair_terms A _ hm u w hu hw ne
  rw [←sym,←excessKernel_symm u w] at hs
  have ratio:=ridge_pair_ratio (ridgeMatrix A) u w V vp hlen (hm _ hu _ hw ne) hnorm
  let L:ℝ:=latticeLength u w
  have hL:2≤L:=by dsimp [L];exact_mod_cast hlen
  have sumratio:2*((L^2-2)/(L*V))≤edgeSurplus A (ridgeMatrix A):=by linarith
  have Lpos:0<L:=by linarith
  have Vb:V≤2*H^2:=hV
  have ratio':(L^2-2)/(2*(L*H^2))≤(L^2-2)/(L*V):=by
    apply div_le_div_of_nonneg_left (by nlinarith [sq_nonneg (L-2)]) (by positivity)
    linarith [mul_le_mul_of_nonneg_left Vb Lpos.le]
  have reduce (C:ℝ)(hC:C*L≤L^2-2):C/H^2≤edgeSurplus A (ridgeMatrix A):=by
    calc _ ≤ (L^2-2)/(L*H^2) :=by
           rw [div_le_div_iff₀ (by positivity) (by positivity)]
           nlinarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg H)]
         _ = 2*((L^2-2)/(2*(L*H^2))) :=by ring
         _ ≤ _ :=by linarith
  refine ⟨reduce 1 (by nlinarith [sq_nonneg (L-2)]),?_⟩
  intro hi;have hh:3≤L:=by dsimp [L];exact_mod_cast hi
  exact reduce 2 (by nlinarith [sq_nonneg (L-3)])
#print axioms single_ridge_threshold
end DouaiSharp
