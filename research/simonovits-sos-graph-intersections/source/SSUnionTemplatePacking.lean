module
public import SSUnionTemplateBase
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- The exact antichain property bounds every label fibre, including
families wholly unrelated to the original witness rows. -/
lemma label_fiber_bound {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hs:0<s) (hd:DensityTemplate N s A)
    {col:Edge N→Bool} {b:Bool} {F:Finset (Finset (Fin s))}
    (hF:MonoLabelFamily A col b F) {i j:Fin N} (hij:i≠j) :
    (F.filter (fun B=>label A i j⊆B)).card≤s+1 := by
  classical
  let L:=label A i j
  let C:=F.filter (fun B=>L⊆B)
  have hw : ∀ B∈C,∃ z:Option (Fin s),
      (∀ v,z=some v→v∈B\L) ∧ (z=none→B=L) := by
    intro B hB
    by_cases he:B=L
    · exact ⟨none,by simp,fun _=>he⟩
    · have hsub:L⊆B := (mem_filter.mp hB).2
      have hne:(B\L).Nonempty := by
        by_contra h
        have hem:B\L=∅:=Finset.not_nonempty_iff_eq_empty.mp h
        have hBL:B⊆L := Finset.sdiff_eq_empty_iff_subset.mp hem
        exact he (Finset.Subset.antisymm hBL hsub)
      obtain ⟨v,hv⟩:=hne
      refine ⟨some v,?_,by simp⟩
      intro w hw
      have he' : v=w := Option.some.inj hw
      rwa [←he']
  choose key hkey using hw
  let f : C→Option (Fin s):=fun B=>key B.1 B.2
  have hinj:Function.Injective f := by
    intro B D he
    apply Subtype.ext
    by_contra hne
    have hB : B.1∈F := (mem_filter.mp B.2).1
    have hD : D.1∈F := (mem_filter.mp D.2).1
    have hBL : L⊆B.1 := (mem_filter.mp B.2).2
    have hDL : L⊆D.1 := (mem_filter.mp D.2).2
    have hI:B.1∩D.1=L := label_inter_eq hs hd hF hB hD hne hij hBL hDL
    rcases hcase : f B with _|v
    · have hb := (hkey B.1 B.2).2 hcase
      have hDcase:f D=none := he.symm.trans hcase
      have hd' := (hkey D.1 D.2).2 hDcase
      exact hne (hb.trans hd'.symm)
    · have hBv := (hkey B.1 B.2).1 v hcase
      have hDcase:f D=some v := he.symm.trans hcase
      have hDv := (hkey D.1 D.2).1 v hDcase
      have hv:v∈L := by
        rw [←hI]
        exact mem_inter.mpr ⟨(mem_sdiff.mp hBv).1,(mem_sdiff.mp hDv).1⟩
      exact (mem_sdiff.mp hBv).2 hv
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [C,L] using hcard

/-- The actual graph whose edges are witness labels contained in B. -/
noncomputable def witnessGraph {N s:ℕ} (A:Fin N→Finset (Fin s)) (B:Finset (Fin s)) : Graph N :=
  univ.filter fun e=>e.1<e.2 ∧ labelEdge A e⊆B

lemma mem_witnessGraph {N s:ℕ} {A:Fin N→Finset (Fin s)} {B:Finset (Fin s)} {e:Edge N} :
    e∈witnessGraph A B ↔ e.1<e.2 ∧ labelEdge A e⊆B := by
  classical
  simp [witnessGraph]

lemma witness_valid {N s:ℕ} (A:Fin N→Finset (Fin s)) (B:Finset (Fin s)) :
    Valid (witnessGraph A B) := fun _e he=>(mem_witnessGraph.mp he).1

lemma witness_contains_label {N s:ℕ} {A:Fin N→Finset (Fin s)}
    {B:Finset (Fin s)} {i j:Fin N} (hne:i≠j) (h:label A i j⊆B) :
    edge i j∈witnessGraph A B := by
  apply mem_witnessGraph.mpr
  refine ⟨?_,?_⟩
  · rcases lt_or_gt_of_ne hne with hl|hr
    · rw [edge_of_le hl.le]
      exact hl
    · rw [edge_comm,edge_of_le hr.le]
      exact hr
  · rwa [labelEdge_edge]

def IsMatching {N:ℕ} (W:Finset (Edge N)) : Prop :=
  Valid W ∧ ∀e∈W,∀f∈W,e≠f→Disjoint (edgeEnds e) (edgeEnds f)

lemma matching_subset {N:ℕ} {W U:Finset (Edge N)} (h:IsMatching W) (hsub:U⊆W) :
    IsMatching U :=
  ⟨fun e he=>h.1 e (hsub he),fun e he f hf hne=>h.2 e (hsub he) f (hsub hf) hne⟩

lemma label_union_sub {N s:ℕ} {A:Fin N→Finset (Fin s)} {B:Finset (Fin s)}
    {W:Finset (Edge N)} (hW:W⊆witnessGraph A B) :
    W.biUnion (labelEdge A)⊆B := by
  intro x hx
  obtain ⟨e,he,hx⟩:=mem_biUnion.mp hx
  exact (mem_witnessGraph.mp (hW he)).2 hx

lemma template_matching_small {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hd:DensityTemplate N s A) {B:Finset (Fin s)}
    (hsmall:100*B.card<85*s) {W:Finset (Edge N)} (hW:W⊆witnessGraph A B)
    (hm:IsMatching W) : W.card≤7 := by
  by_contra hh
  obtain ⟨U,hUW,hU8⟩:=Finset.exists_subset_card_eq (show 8≤W.card by omega)
  have hu:=matching_subset hm hUW
  have hsp:=hd.spread U ⟨hu.1,hU8,hu.2⟩
  have hc:=Finset.card_le_card (label_union_sub (hUW.trans hW))
  omega

lemma incident_card_le_deg {N:ℕ} {J:Graph N} (hJ:Valid J) (v:Fin N) :
    (J.filter (fun e=>v∈edgeEnds e)).card≤deg J v := by
  classical
  have hsub : J.filter (fun e=>v∈edgeEnds e) ⊆ (neighbors J v).image (edge v) := by
    intro e he
    obtain ⟨hE,hv⟩:=mem_filter.mp he
    simp only [edgeEnds,mem_insert,mem_singleton] at hv
    rcases hv with hv|hv
    · subst v
      exact mem_image.mpr ⟨e.2,mem_neighbors.mpr (graph_mem_adj hJ hE),edge_of_le (hJ e hE).le⟩
    · subst v
      exact mem_image.mpr ⟨e.1,mem_neighbors.mpr (adj_symm (graph_mem_adj hJ hE)),by
        rw [edge_comm,edge_of_le (hJ e hE).le]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le)

/-- An actual maximum matching yields an actual endpoint cover. -/
lemma small_matching_cover {N:ℕ} (J:Graph N) (hJ:Valid J)
    (hsmall:∀ W⊆J,IsMatching W→W.card≤7) :
    ∃ C:Finset (Fin N),C.card≤14 ∧ ∀ e∈J,e.1∈C∨e.2∈C := by
  classical
  let X:=J.powerset.filter IsMatching
  have hne:X.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [IsMatching,Valid]⟩⟩
  obtain ⟨W,hW,hmax⟩:=X.exists_max_image Finset.card hne
  obtain ⟨hWsub,hm⟩:=mem_filter.mp hW
  have hs:W⊆J:=mem_powerset.mp hWsub
  have hcard:=hsmall W hs hm
  let C:=W.biUnion edgeEnds
  refine ⟨C,?_,?_⟩
  · have hcount : C.card≤∑e∈W,(edgeEnds e).card := Finset.card_biUnion_le
    have hsum : (∑e∈W,(edgeEnds e).card)=W.card*2 := by
      calc
        _ = ∑ _e∈W,(2:ℕ) := by apply Finset.sum_congr rfl;intro e he;exact edgeEnds_card (hm.1 e he)
        _ = _ := by simp
    rw [hsum] at hcount
    omega
  · intro e he
    by_contra heC
    have hd : ∀ f∈W,Disjoint (edgeEnds e) (edgeEnds f) := by
      intro f hf
      apply Finset.disjoint_left.mpr
      intro v hve hvf
      have hvC:v∈C := mem_biUnion.mpr ⟨f,hf,hvf⟩
      simp only [edgeEnds,mem_insert,mem_singleton] at hve
      rcases hve with hve|hve
      · exact heC (Or.inl (hve ▸ hvC))
      · exact heC (Or.inr (hve ▸ hvC))
    have hnot:e∉W := by
      intro heW
      have hd' := Finset.disjoint_left.mp (hd e heW)
      exact hd' (mem_insert_self _ _) (mem_insert_self _ _)
    have hi:insert e W∈X := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hs),?_⟩
      refine ⟨fun f hf=>hJ f (insert_subset he hs hf),?_⟩
      intro f hf g hg hfg
      rcases mem_insert.mp hf with hfe|hfW
      · rcases mem_insert.mp hg with hge|hgW
        · exact (hfg (hfe.trans hge.symm)).elim
        · rw [hfe]
          exact hd g hgW
      · rcases mem_insert.mp hg with hge|hgW
        · rw [hge]
          exact (hd f hfW).symm
        · exact hm.2 f hfW g hgW hfg
    have hle:=hmax (insert e W) hi
    rw [card_insert_of_notMem hnot] at hle
    omega

lemma low_degree_witness_bound {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hd:DensityTemplate N s A) {B:Finset (Fin s)} (hsmall:100*B.card<85*s)
    (hdeg:∀ i:Fin N,deg (witnessGraph A B) i≤7) :
    (witnessGraph A B).card≤98 := by
  classical
  let J:=witnessGraph A B
  have hJ:=witness_valid A B
  obtain ⟨C,hC,hcov⟩:=small_matching_cover J hJ
    (fun W hW hm=>template_matching_small hd hsmall hW hm)
  have hsub:J⊆C.biUnion (fun i=>J.filter (fun e=>i∈edgeEnds e)) := by
    intro e he
    rcases hcov e he with hh|hh
    · exact mem_biUnion.mpr ⟨e.1,hh,mem_filter.mpr ⟨he,mem_insert_self _ _⟩⟩
    · exact mem_biUnion.mpr ⟨e.2,hh,mem_filter.mpr ⟨he,mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have hh : J.card≤∑i∈C,(J.filter (fun e=>i∈edgeEnds e)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hh' : (∑i∈C,(J.filter (fun e=>i∈edgeEnds e)).card)≤C.card*7 := by
    calc
      _ ≤ ∑ _i∈C,(7:ℕ) := Finset.sum_le_sum fun i _=>(incident_card_le_deg hJ i).trans (hdeg i)
      _ = _ := by simp
  change J.card≤98
  omega

end SSGraphIntersections.UnionCounterexample
