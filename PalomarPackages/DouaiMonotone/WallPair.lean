module
public import RidgeGluing

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def walls (F:Fan (L k) k) : Finset (Finset (L k)) :=
  (F.maxCones.biUnion (fun s=>s.powerset)).filter (fun w=>w.card=k+1)

theorem mem_walls (F:Fan (L k) k) (w:Finset (L k)) :
    w∈walls F↔w.card=k+1∧∃ s∈F.maxCones,w⊆s := by
  unfold walls
  simp [and_comm]

noncomputable def wallNeighbor (F:Fan (L k) k) (w:↥(walls F)) : WallNeighbors F w.val :=
  Classical.choice (WallNeighbors.exists_of_containing F w.val
    ((mem_walls F w.val).mp w.property).1 ((mem_walls F w.val).mp w.property).2)

noncomputable def normalOf (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (s:Finset (L k)) (hs:s∈F.maxCones) : L k :=
  Classical.choose (hprof s hs)

theorem normalOf_spec (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (s:Finset (L k)) (hs:s∈F.maxCones) : NormalProfile P s (normalOf P F hprof s hs) :=
  Classical.choose_spec (hprof s hs)

noncomputable def leftNormal (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (w:↥(walls F)) : L k :=
  normalOf P F hprof _ (wallNeighbor F w).left_present

noncomputable def rightNormal (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (w:↥(walls F)) : L k :=
  normalOf P F hprof _ (wallNeighbor F w).right_present

theorem leftNormal_spec (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z) (w:↥(walls F)) :
    NormalProfile P (insert (wallNeighbor F w).left w.val) (leftNormal P F hprof w) :=
  normalOf_spec P F hprof _ _

theorem rightNormal_spec (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z) (w:↥(walls F)) :
    NormalProfile P (insert (wallNeighbor F w).right w.val) (rightNormal P F hprof w) :=
  normalOf_spec P F hprof _ _

theorem shared_wall_mem_walls (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    {u z:L k} {w:Finset (L k)} (hw:w∈fullShared P F u z) :
    w∈walls F := by
  obtain ⟨N,hpu,hpz⟩:=fullShared_is_wall P F hw
  exact (mem_walls F w).mpr ⟨(mem_filter.mp hw).2,insert N.left w,N.left_present,subset_insert _ _⟩

/-- Every full shared wall is identified by its unordered pair of
actual neighboring support normals, with no duplicate cone choices. -/
theorem fullShared_iff_normals (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (w:↥(walls F)) {u z:L k} (_hne:u≠z) :
    w.val∈fullShared P F u z↔
      (leftNormal P F hprof w=u∧rightNormal P F hprof w=z)∨
      (leftNormal P F hprof w=z∧rightNormal P F hprof w=u) := by
  let N:=wallNeighbor F w
  have hl:=leftNormal_spec P F hprof w
  have hr:=rightNormal_spec P F hprof w
  constructor
  · intro h
    obtain ⟨M,hM1,hM2⟩:=fullShared_is_wall P F h
    rcases N.same_pair M with ⟨he1,he2⟩|⟨he1,he2⟩
    · left
      constructor
      · apply normalProfile_unique P F hray N.left_present hl
        rw [he1]
        exact hM1
      · apply normalProfile_unique P F hray N.right_present hr
        rw [he2]
        exact hM2
    · right
      constructor
      · apply normalProfile_unique P F hray N.left_present hl
        rw [he1]
        exact hM2
      · apply normalProfile_unique P F hray N.right_present hr
        rw [he2]
        exact hM1
  · intro h
    have hinter:insert N.left w.val∩insert N.right w.val=w.val := by
      ext r
      constructor
      · intro hr
        rcases mem_insert.mp (mem_inter.mp hr).1 with he|he
        · subst r
          rcases mem_insert.mp (mem_inter.mp hr).2 with h|h
          · exact (N.distinct h).elim
          · exact (N.left_out h).elim
        · exact he
      · exact fun hr=>mem_inter.mpr ⟨mem_insert_of_mem hr,mem_insert_of_mem hr⟩
    have hcard:=((mem_walls F w.val).mp w.property).1
    apply mem_filter.mpr
    refine ⟨?_,hcard⟩
    apply (mem_sharedFaces P F u z w.val).mpr
    rcases h with ⟨he1,he2⟩|⟨he1,he2⟩
    · exact ⟨insert N.left w.val,N.left_present,insert N.right w.val,N.right_present,
        he1 ▸ hl,he2 ▸ hr,hinter.symm⟩
    · exact ⟨insert N.right w.val,N.right_present,insert N.left w.val,N.left_present,
        he2 ▸ hr,he1 ▸ hl,by rw [Finset.inter_comm];exact hinter.symm⟩

#print axioms fullShared_iff_normals
end DouaiBarycentric


