module
public import ChartMatch

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

theorem sec_weighted_pair (P:ReflexiveHV (Dim k))
    (hstrict:∀ u∈P.normals,FacetStrict P u)
    {u z:L k} (hu:u∈P.normals) (hz:z∈P.normals) :
    (if reindexZ u=reindexZ z then 0 else
      secEntry (reindexed P).normals (reindexZ u) (reindexZ z) (fun _=>1)*
        (DouaiSharp.latticeLength (reindexZ u) (reindexZ z):ℝ)^2)=
    if (u,z)∈adjacentPairs P then
      (dualLength u z:ℝ)*ridgeNormVolume P u z/(k.factorial:ℝ) else 0 := by
  let A:=(reindexed P).normals
  let U:=reindexZ u
  let Z:=reindexZ z
  have hU:U∈A:=mem_image.mpr ⟨u,hu,rfl⟩
  have hZ:Z∈A:=mem_image.mpr ⟨z,hz,rfl⟩
  have hexp:∀ v∈A,exposedAt A v:=reindexed_facetStrict P hstrict
  have hcompact:IsCompact (bodyOn A):=hv_compact (reindexed P)
  by_cases h:u=z
  · subst z
    simp [mem_adjacentPairs]
  have hne:U≠Z:=fun he=>h (reindexZ_injective he)
  rw [ite_eq_right hne]
  change secEntry A U Z (fun _=>1)*(DouaiSharp.latticeLength U Z:ℝ)^2=_
  by_cases hw:∃ w∈(reindexed P).vertices,dotProduct U w=1∧dotProduct Z w=1
  · obtain ⟨w,_,huw,hzw⟩:=hw
    obtain ⟨e,coord,jac⟩:=exists_measured_ridge_chart U Z w hne huw hzw
    have hL:0<(DouaiSharp.latticeLength U Z:ℝ):=by exact_mod_cast DouaiSharp.length_pos hne
    let g:=trueChart e (DouaiSharp.latticeLength U Z:ℝ) hL.ne'
    have gu:∀ x,(g x).1=dotProduct (castVec U) x:=fun x=>(coord x).1
    have gz:∀ x,(g x).2.1=dotProduct (castVec Z) x:=fun x=>(coord x).2
    rw [sec_from_chart A U Z hU hZ hne hcompact hexp g gu gz _ (inv_pos.mpr hL) jac]
    by_cases hr:RidgeStrict P u z
    · have hp:(u,z)∈adjacentPairs P:=(mem_adjacentPairs P u z).mpr ⟨hu,hz,h,hr⟩
      rw [ite_eq_left hp]
      have he:=ridgeNormVolume_eq_true_section P hstrict hp e hL.ne' gu gz
      rw [he]
      have hlen:DouaiSharp.latticeLength U Z=dualLength u z:=reindex_length u z
      rw [←hlen]
      have hk:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
      field_simp
      rfl
    · have hp:(u,z)∉adjacentPairs P:=fun hp=>hr ((mem_adjacentPairs P u z).mp hp).2.2.2
      rw [ite_eq_right hp]
      have hrfin:¬RidgeStrictFin A U Z:=fun hi=>hr ((ridgeStrict_reindex P u z).mpr hi)
      have hnull:=nonadjacent_section_null_fin A U Z hU hZ hne hexp g gu gz hrfin
      rw [hnull,ENNReal.toReal_zero,mul_zero,zero_mul]
  · have hzero:secEntry A U Z (fun _=>1)=0 := by
      obtain ⟨e,gu⟩:=facet_chart_from_hv (reindexed P) A (Finset.Subset.refl _) rfl U hU (hexp U hU)
      exact (secondary_disjoint_neighbourhood (reindexed P) A (Finset.Subset.refl _) rfl U Z hU hZ hne hw _ gu (facetChart_preserving e)).self_of_nhds.deriv
    rw [hzero,zero_mul]
    have hn:(u,z)∉adjacentPairs P := by
      intro hp
      have hr:=((mem_adjacentPairs P u z).mp hp).2.2.2
      obtain ⟨x,hx,hxz,hothers⟩:=(ridgeStrict_reindex P u z).mp hr
      have hbody:x∈bodyOn A := by
        intro v hv
        by_cases he:v=U
        · simpa [he] using le_of_eq hx
        by_cases hz':v=Z
        · simpa [hz'] using le_of_eq hxz
        exact (hothers v hv he hz').le
      exact hw (DouaiSharp.common_lattice_vertex (reindexed P) hU hZ hbody hx hxz)
    rw [ite_eq_right hn]

/-- Exact bridge between the analytic mixed support derivatives
and the actual intrinsic lattice ridge sum. Both sums are ordered. -/
theorem analytic_weighted_ridge_sum (P:ReflexiveHV (Dim k))
    (hstrict:∀ u∈P.normals,FacetStrict P u) :
    (∑ u∈(reindexed P).normals,∑ z∈(reindexed P).normals,
      if u=z then 0 else secEntry (reindexed P).normals u z (fun _=>1)*
        (DouaiSharp.latticeLength u z:ℝ)^2)=
    (∑ p∈adjacentPairs P,(dualLength p.1 p.2:ℝ)*ridgeNormVolume P p.1 p.2)/(k.factorial:ℝ) := by
  classical
  have he: (∑ u∈(reindexed P).normals,∑ z∈(reindexed P).normals,
      if u=z then 0 else secEntry (reindexed P).normals u z (fun _=>1)*(DouaiSharp.latticeLength u z:ℝ)^2)
      =∑ u∈P.normals,∑ z∈P.normals,if (u,z)∈adjacentPairs P then
      (dualLength u z:ℝ)*ridgeNormVolume P u z/(k.factorial:ℝ) else 0 := by
    change (∑ u∈P.normals.image reindexZ,∑ z∈P.normals.image reindexZ,
      if u=z then 0 else secEntry (reindexed P).normals u z (fun _=>1)*(DouaiSharp.latticeLength u z:ℝ)^2)=_
    rw [sum_image (fun _ _ _ _ h=>reindexZ_injective h)]
    apply sum_congr rfl
    intro u hu
    rw [sum_image (fun _ _ _ _ h=>reindexZ_injective h)]
    apply sum_congr rfl
    intro z hz
    exact sec_weighted_pair P hstrict hu hz
  rw [he,←Finset.sum_product']
  rw [←sum_filter]
  have hfilter:(P.normals×ˢP.normals).filter (fun p=>p∈adjacentPairs P)=adjacentPairs P := by
    ext p
    rw [mem_filter]
    constructor
    · exact And.right
    · intro hp
      exact ⟨(mem_filter.mp hp).1,hp⟩
  rw [hfilter,Finset.sum_div]

#print axioms sec_weighted_pair
#print axioms analytic_weighted_ridge_sum
end DouaiBarycentric


