module
public import LinearSetSquare
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial Module
noncomputable section

/-- Every nonscattered maximal-rank binary linear set misses at least n−2
finite slopes in a projective chart. Equivalently its projective point count
is at most 2^n−n+2. -/
theorem binary_linear_set_nonscattered_gap {K:Type*} [hK:Field K] [hF:Fintype K] [hP:CharP K 2]
    [hA:Algebra (ZMod 2) K] (n:ℕ)(hc:Fintype.card K=2^n)(U:Submodule (ZMod 2) (K×K))
    (hr:finrank (ZMod 2) U=n)(hu:NonScattered U) : linearSetCount U+n≤2^n+2 := by
  let _:=Classical.decEq K
  obtain ⟨g,f,hg⟩:=linear_set_graph_form n U hr hc
  let W:=U.map (g.restrictScalars (ZMod 2)).toLinearMap
  change ∀p:K×K,p∈W↔p.2=f p.1 at hg
  have hW:NonScattered W:=nonScattered_map g U hu
  have hcount:linearSetCount U=2^n-(missingValues f).card:=by
    rw [←linearSetCount_map g U,graph_point_count W f hg,hc]
  let m:ℕ:=(missingValues f).card
  let e:ℕ:=extraTotal f
  have hm:m=2*e+1:=by have h:=missing_card_extra W f hg;omega
  have he:0<e:=extra_total_positive W f hg hW
  have hml:m≤2^n:=by rw [←hc];exact card_le_univ _
  by_cases hmn:n≤m+2
  · omega
  exfalso
  have hmln:m+3≤n:=by omega
  have hle:2*(e+1)≤2^n:=by have hp:=Nat.lt_two_pow_self (n:=n);omega
  let b:=Module.finBasisOfFinrankEq (ZMod 2) K (field_finrank_two hc)
  let A:=mooreTransform b f
  have hA:dicksonPolynomial A=slopePoly f:=moore_transform_product b f
  have hprod:=slope_square_product W f hg
  rw [←hA,hc] at hprod
  have hd:=dickson_reverse_coeff_double A (mooreTransform_frob hc b f)
  have hpow (r:K):r^(2^n)=r:=by rw [←hc,FiniteField.pow_card]
  have hp:=square_missing_principal hle A (missingValues f) (extraPoly f) hm
    (extraPoly_monic f) (extraPoly_degree f) hd hpow hprod
  obtain ⟨B,a,ha,hp⟩:=proper_principal_enum hmln A (missingValues f) rfl hp
  exact many_label_principal_impossible_fin m (by omega) B a ha hp

#print axioms binary_linear_set_nonscattered_gap
end
end BinaryTwoClub
