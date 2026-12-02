module
public import WallPair

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def adjacentPairs (P:ReflexiveHV (Dim k)) : Finset (L k×L k) :=
  (P.normals×ˢP.normals).filter (fun p=>p.1≠p.2 ∧ RidgeStrict P p.1 p.2)

theorem mem_adjacentPairs (P:ReflexiveHV (Dim k)) (u z:L k) :
    (u,z)∈adjacentPairs P↔u∈P.normals∧z∈P.normals∧u≠z∧RidgeStrict P u z := by
  simp [adjacentPairs,and_assoc]

theorem ridgeChart_of_pair (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (hstrict:∀ u∈P.normals,FacetStrict P u)
    {u z:L k} (hp:(u,z)∈adjacentPairs P) :
    Nonempty (RidgeChart u z) := by
  obtain ⟨hu,hz,hne,hr⟩:=(mem_adjacentPairs P u z).mp hp
  obtain ⟨w,hw⟩:=(ridge_wall_correspondence P F hray hprof hstrict hu hz hne).mp hr
  obtain ⟨N,hpu,hpz⟩:=fullShared_is_wall P F hw
  have hnon:w.Nonempty:=card_pos.mp (by rw [(mem_filter.mp hw).2];omega)
  obtain ⟨p,_,hpu',hpz'⟩:=common_lattice_vertex P F hray N hnon hpu hpz
  exact ridgeChart_exists u z p hne hpu' hpz'

noncomputable def ridgeNormVolume (P:ReflexiveHV (Dim k)) (u z:L k) : ℝ :=
  if h:Nonempty (RidgeChart u z) then
    (k.factorial:ℝ)*(volume (ridgeBody P (Classical.choice h))).toReal else 0

theorem ridgeNormVolume_glue (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (hstrict:∀ u∈P.normals,FacetStrict P u)
    {u z:L k} (hp:(u,z)∈adjacentPairs P) :
    ridgeNormVolume P u z=∑ w∈fullShared P F u z,∏ r∈w,(P.heightZ r:ℝ)⁻¹ := by
  have hC:=ridgeChart_of_pair P F hray hprof hstrict hp
  unfold ridgeNormVolume
  rw [dite_eq_left hC]
  obtain ⟨hu,hz,hne,hr⟩:=(mem_adjacentPairs P u z).mp hp
  exact ridgeBody_normalized_volume P F hray hprof hu hz (hstrict u hu) (hstrict z hz) hne hr (Classical.choice hC)

theorem dualLength_symm (u z:L k) : dualLength u z=dualLength z u := by
  unfold dualLength
  congr 1
  funext i
  rw [←Int.natAbs_neg,neg_sub]

noncomputable def wallWeight (P:ReflexiveHV (Dim k)) (w:Finset (L k)) : ℝ :=
  ∏ r∈w,(P.heightZ r:ℝ)⁻¹

theorem fullShared_sum_walls (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    {u z:L k} :
    ∑ w∈fullShared P F u z,wallWeight P w=
      ∑ w:↥(walls F),if w.val∈fullShared P F u z then wallWeight P w.val else 0 := by
  classical
  change _=∑ w∈(walls F).attach,if w.val∈fullShared P F u z then wallWeight P w.val else 0
  rw [sum_attach (walls F) (fun w=>if w∈fullShared P F u z then wallWeight P w else 0)]
  have hsub:fullShared P F u z⊆walls F:=fun w hw=>shared_wall_mem_walls P F hw
  rw [←sum_subset hsub (fun w _ hw=>by simp [hw])]
  apply sum_congr rfl
  intro w hw
  simp [hw]

/-- Each genuinely bending wall occurs in exactly two ordered
adjacent-pair fibers, and zero-bend walls contribute zero. -/
theorem wall_double_fiber (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (hstrict:∀ u∈P.normals,FacetStrict P u)
    (w:↥(walls F)) :
    (∑ p∈adjacentPairs P,if w.val∈fullShared P F p.1 p.2 then
      (dualLength p.1 p.2:ℝ) else 0)=2*(bend P F w.val (wallNeighbor F w):ℝ) := by
  let u:=leftNormal P F hprof w
  let z:=rightNormal P F hprof w
  let N:=wallNeighbor F w
  have hu:=leftNormal_spec P F hprof w
  have hz:=rightNormal_spec P F hprof w
  have hb:bend P F w.val N=(dualLength u z:ℤ):=bend_eq_dualLength P F hray N hu hz
  by_cases h:u=z
  · have hzero:bend P F w.val N=0 := (bend_zero_iff P F hray N hu hz).mpr h
    rw [show wallNeighbor F w=N from rfl,hzero]
    norm_cast
    rw [mul_zero]
    apply sum_eq_zero
    intro p hp
    have hne:=((mem_adjacentPairs P p.1 p.2).mp hp).2.2.1
    apply ite_eq_right
    intro hw
    have heq:leftNormal P F hprof w=rightNormal P F hprof w:=h
    rcases (fullShared_iff_normals P F hray hprof w hne).mp hw with ⟨he1,he2⟩|⟨he1,he2⟩
    · exact hne (he1.symm.trans (heq.trans he2))
    · exact hne (he2.symm.trans (heq.symm.trans he1))
  · have hwall:w.val.Nonempty:=card_pos.mp (by rw [((mem_walls F w.val).mp w.property).1];omega)
    have hp1:RidgeStrict P u z:=ridgeStrict_of_wall P F hray hstrict N hwall hu hz h
    have hp2:RidgeStrict P z u:=by
      obtain ⟨y,hy,hzy,hys⟩:=hp1
      exact ⟨y,hzy,hy,fun v hv hvz hvu=>hys v hv hvu hvz⟩
    have hpair1:(u,z)∈adjacentPairs P:=(mem_adjacentPairs P u z).mpr ⟨hu.1,hz.1,h,hp1⟩
    have hpair2:(z,u)∈adjacentPairs P:=(mem_adjacentPairs P z u).mpr ⟨hz.1,hu.1,Ne.symm h,hp2⟩
    have hw1:w.val∈fullShared P F u z :=
      (fullShared_iff_normals P F hray hprof w h).mpr (Or.inl ⟨rfl,rfl⟩)
    have hw2:w.val∈fullShared P F z u :=
      (fullShared_iff_normals P F hray hprof w (Ne.symm h)).mpr (Or.inr ⟨rfl,rfl⟩)
    have hsum:∑ p∈adjacentPairs P,(if w.val∈fullShared P F p.1 p.2 then (dualLength p.1 p.2:ℝ) else 0)=
      ∑ p∈({(u,z),(z,u)}:Finset (L k×L k)),(if w.val∈fullShared P F p.1 p.2 then (dualLength p.1 p.2:ℝ) else 0) := by
      symm
      apply sum_subset
      · intro p hp
        simp at hp
        rcases hp with rfl|rfl <;> assumption
      · intro p hp hnot
        apply ite_eq_right
        intro hw
        have hne:=((mem_adjacentPairs P p.1 p.2).mp hp).2.2.1
        rcases (fullShared_iff_normals P F hray hprof w hne).mp hw with ⟨he1,he2⟩|⟨he1,he2⟩
        · apply hnot
          exact mem_insert.mpr (Or.inl (Prod.ext he1.symm he2.symm))
        · apply hnot
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext he2.symm he1.symm)))
    rw [hsum,sum_insert (by simp [h]),sum_singleton]
    simp only [hw1,hw2,ite_true,dualLength_symm z u]
    have hbR:(bend P F w.val N:ℝ)=(dualLength u z:ℝ):=by exact_mod_cast hb
    rw [show wallNeighbor F w=N from rfl,hbR]
    ring

#print axioms wall_double_fiber
#print axioms ridgeNormVolume_glue
end DouaiBarycentric


