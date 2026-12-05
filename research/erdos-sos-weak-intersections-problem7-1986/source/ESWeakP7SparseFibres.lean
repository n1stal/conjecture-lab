module
public import ESWeakP7SparseBase

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

noncomputable def indepSets {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) : Finset (Finset α) :=
  S.powerset.filter (Independent G)

lemma mem_indepSets {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S I:Finset α}:
    I∈indepSets G S↔I⊆S∧Independent G I:=by simp [indepSets]

noncomputable def outNeigh {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) (v:α) : Finset α :=
  S\insert v (neighbors G S v)

noncomputable def availableNeighbors {α:Type*} [DecidableEq α] (G:Finset (Finset α))
    (S:Finset α) (v:α) (P:Finset α):Finset α :=
  (neighbors G S v).filter (fun u=>∀x∈P,({u,x}:Finset α)∉G)

lemma out_mem {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S:Finset α} {v x:α}:
    x∈outNeigh G S v↔x∈S∧x≠v∧x∉neighbors G S v:=by
  simp [outNeigh,mem_sdiff,mem_insert,not_or]

lemma available_mem {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S P:Finset α} {v u:α}:
    u∈availableNeighbors G S v P↔u∈neighbors G S v∧∀x∈P,({u,x}:Finset α)∉G:=by
  simp [availableNeighbors]

noncomputable def indepFibre {α:Type*} [DecidableEq α] (G:Finset (Finset α))
    (S:Finset α) (v:α) (P:Finset α):Finset (Finset α):=
  (indepSets G S).filter (fun I=>I∩outNeigh G S v=P)

/-- Exactly the literal local independent-set choices conditional on the
outside of a closed neighborhood: v alone, or any subset of its free
neighbors. This uses actual absence of triangles. -/
theorem indep_fibre_shape {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S P:Finset α}
    (hU:Uniform 2 G) (hTri:triangleCount G S=0) {v:α} (hv:v∈S)
    (hP:P∈indepSets G (outNeigh G S v)):
    indepFibre G S v P=insert (insert v P)
      ((availableNeighbors G S v P).powerset.image (fun Q=>P∪Q)):=by
  classical
  have hPP:=mem_indepSets.mp hP
  let N:=neighbors G S v
  let O:=outNeigh G S v
  let A:=availableNeighbors G S v P
  have hN:N⊆S:=neighbors_subset G S v
  have hPS:P⊆S:=fun x hx=>(out_mem.mp (hPP.1 hx)).1
  have hPn:Independent G P:=hPP.2
  have hNA:Independent G N:=no_triangle_neighborhood_independent hU hTri hv
  have hvP:v∉P:=fun h=>(out_mem.mp (hPP.1 h)).2.1 rfl
  have hPN:∀x∈P,x∉N:=fun x hx=>(out_mem.mp (hPP.1 hx)).2.2
  have hvN:v∉N:=fun h=>(neighbors_mem.mp h).2.1 rfl
  have hAO:A⊆N:=fun x hx=>(available_mem.mp hx).1
  ext I
  constructor
  · intro hI
    have hi:=mem_filter.mp hI
    have hs:=mem_indepSets.mp hi.1
    have hIP:I∩O=P:=hi.2
    have hPI:P⊆I:=by rw [←hIP];exact inter_subset_left
    by_cases hIv:v∈I
    · apply mem_insert.mpr;left
      apply subset_antisymm
      · intro x hx
        by_cases h:x=v
        · simp [h]
        · have hnot:x∉N:=by
            intro hN';exact hs.2 _ (neighbors_mem.mp hN').2.2 (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hIv⟩)
          have hO:x∈O:=out_mem.mpr ⟨hs.1 hx,h,hnot⟩
          have hp:x∈P:=by rw [←hIP];exact mem_inter.mpr ⟨hx,hO⟩
          exact mem_insert_of_mem hp
      · exact insert_subset_iff.mpr ⟨hIv,hPI⟩
    · let Q:=I∩N
      have hQ:Q⊆A:=by
        intro x hx
        have hh:=mem_inter.mp hx
        apply available_mem.mpr
        refine ⟨hh.2,?_⟩
        intro y hy he
        exact hs.2 _ he (insert_subset_iff.mpr ⟨hh.1,singleton_subset_iff.mpr (hPI hy)⟩)
      apply mem_insert.mpr;right
      refine mem_image.mpr ⟨Q,mem_powerset.mpr hQ,?_⟩
      apply subset_antisymm
      · exact union_subset hPI inter_subset_left
      · intro x hx
        by_cases hn:x∈N
        · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hx,hn⟩))
        · have hne:x≠v:=fun h=>hIv (h ▸ hx)
          have hO:x∈O:=out_mem.mpr ⟨hs.1 hx,hne,hn⟩
          exact mem_union.mpr (Or.inl (hIP ▸ mem_inter.mpr ⟨hx,hO⟩))
  · intro hI
    rcases mem_insert.mp hI with he|he
    · subst I
      apply mem_filter.mpr
      constructor
      · apply mem_indepSets.mpr
        refine ⟨insert_subset_iff.mpr ⟨hv,hPS⟩,?_⟩
        rw [independent_pairs hU]
        intro a ha b hb hab hE
        rcases mem_insert.mp ha with h|h <;> rcases mem_insert.mp hb with k|k
        · exact hab (h.trans k.symm)
        · subst a
          exact hPN b k (neighbors_mem.mpr ⟨hPS k,hab.symm,by simpa [pair_comm] using hE⟩)
        · subst b
          exact hPN a h (neighbors_mem.mpr ⟨hPS h,hab,hE⟩)
        · exact (independent_pairs hU).mp hPn a h b k hab hE
      · ext x
        simp only [mem_inter,mem_insert]
        have hx:x∈P→x∈O:=fun h=>hPP.1 h
        have hn:x=v→x∉O:=fun h ho=>(out_mem.mp ho).2.1 h
        tauto
    · obtain ⟨Q,hQ,rfl⟩:=mem_image.mp he
      have hQA:Q⊆A:=mem_powerset.mp hQ
      have hQN:Q⊆N:=hQA.trans hAO
      have hQS:Q⊆S:=hQN.trans hN
      apply mem_filter.mpr
      constructor
      · apply mem_indepSets.mpr
        refine ⟨union_subset hPS hQS,?_⟩
        rw [independent_pairs hU]
        intro a ha b hb hab hE
        rcases mem_union.mp ha with hp|hq <;> rcases mem_union.mp hb with hp'|hq'
        · exact (independent_pairs hU).mp hPn a hp b hp' hab hE
        · exact (available_mem.mp (hQA hq')).2 a hp (by simpa [pair_comm] using hE)
        · exact (available_mem.mp (hQA hq)).2 b hp' hE
        · exact (independent_pairs hU).mp hNA a (hQN hq) b (hQN hq') hab hE
      · ext x
        simp only [mem_inter,mem_union]
        have hpo:x∈P→x∈O:=fun h=>hPP.1 h
        have hqo:x∈Q→x∉O:=fun h ho=>(out_mem.mp ho).2.2 (hQN h)
        tauto

/-- A local score used in the exact uniform independent-set average. -/
def indepScore {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α) (v:α) (d:ℕ) (I:Finset α):ℕ:=
  (if v∈I then d else 0)+(I∩neighbors G S v).card

lemma indep_fibre_counts {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S P:Finset α}
    (hU:Uniform 2 G) (hTri:triangleCount G S=0) {v:α} (hv:v∈S)
    (hP:P∈indepSets G (outNeigh G S v)) (d:ℕ):
    (indepFibre G S v P).card=1+2^(availableNeighbors G S v P).card ∧
    (∑ I∈indepFibre G S v P,indepScore G S v d I)=d+∑ Q∈(availableNeighbors G S v P).powerset,Q.card:=by
  classical
  let A:=availableNeighbors G S v P
  let N:=neighbors G S v
  let F:=A.powerset.image (fun Q=>P∪Q)
  have hPP:=mem_indepSets.mp hP
  have hvP:v∉P:=fun h=>(out_mem.mp (hPP.1 h)).2.1 rfl
  have hvN:v∉N:=fun h=>(neighbors_mem.mp h).2.1 rfl
  have hPN:∀x∈P,x∉N:=fun x hx=>(out_mem.mp (hPP.1 hx)).2.2
  have hQN (Q:Finset α)(hQ:Q∈A.powerset):Q⊆N:=fun x hx=>(available_mem.mp (mem_powerset.mp hQ hx)).1
  have hPQN (Q:Finset α)(hQ:Q∈A.powerset):(P∪Q)∩N=Q:=by
    ext x
    simp only [mem_inter,mem_union]
    have h1:x∈P→x∉N:=fun h=>hPN x h
    have h2:x∈Q→x∈N:=fun h=>hQN Q hQ h
    tauto
  have hNo:insert v P∉F:=by
    intro h
    obtain ⟨Q,hQ,hq⟩:=mem_image.mp h
    have hvQ:v∉Q:=fun hh=>hvN (hQN Q hQ hh)
    have he:v∈P∪Q:=by rw [hq];simp
    exact (mem_union.mp he).elim hvP hvQ
  have hinj:Set.InjOn (fun Q:Finset α=>P∪Q) ↑(A.powerset):=by
    intro Q hQ Q' hQ' h
    have he:=congrArg (fun R:Finset α=>R∩N) h
    rw [hPQN Q hQ,hPQN Q' hQ'] at he
    exact he
  have hcard:F.card=A.powerset.card:=card_image_of_injOn hinj
  have hscore1:indepScore G S v d (insert v P)=d:=by
    unfold indepScore
    have he:(insert v P∩N)=∅:=by
      apply eq_empty_iff_forall_notMem.mpr;intro x hx
      have hh:=mem_inter.mp hx
      rcases mem_insert.mp hh.1 with h|h
      · exact hvN (h ▸ hh.2)
      · exact hPN x h hh.2
    rw [he];simp
  have hscoreQ (Q:Finset α)(hQ:Q∈A.powerset):indepScore G S v d (P∪Q)=Q.card:=by
    unfold indepScore
    have hvQ:v∉Q:=fun h=>hvN (hQN Q hQ h)
    rw [hPQN Q hQ]
    simp [hvP,hvQ]
  have hshape:indepFibre G S v P=insert (insert v P) F:=indep_fibre_shape hU hTri hv hP
  rw [hshape]
  constructor
  · rw [card_insert_of_notMem hNo,hcard,card_powerset]
    change 2^A.card+1=1+2^A.card
    omega
  · rw [sum_insert hNo,hscore1]
    congr 1
    change (∑ I∈A.powerset.image (fun Q=>P∪Q),indepScore G S v d I)=_
    rw [sum_image hinj]
    exact sum_congr rfl hscoreQ

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.indep_fibre_counts
