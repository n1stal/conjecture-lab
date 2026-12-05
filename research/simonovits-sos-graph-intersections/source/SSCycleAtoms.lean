module
public import SSOscMarker
public import SSOscRelabel
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- A literal connected nonempty 2-regular simple graph, equivalently
an undirected simple cycle after isolated vertices are ignored. -/
structure OCycle {n:ℕ} (C:Graph n) : Prop where
  valid : Valid C
  nonempty : C.Nonempty
  regular : ∀ v∈osupp C,deg C v=2
  connected : ∀ u∈osupp C, ∀ v∈osupp C, ∃ r,v∈oball C u r

def DegTwo {n:ℕ} (G:Graph n) : Prop:=∀v,deg G v≤2
lemma cycleAtom_support_nonempty {n : ℕ} {M : Graph n} (h:OCycle M) : (osupp M).Nonempty := by
  obtain ⟨e,he⟩:=h.nonempty
  exact ⟨e.1,osupp_fst he⟩

lemma cycleAtom_has_all_neighbors {n : ℕ} {M G : Graph n} (hG:DegTwo G)
    (hm:OCycle M) (hMG:M⊆G) {v : Vtx n} (hv:v∈osupp M) :
    neighbors M v=neighbors G v := by
  apply Finset.eq_of_subset_of_card_le (neighbors_mono hMG v)
  change deg G v≤deg M v
  rw [hm.regular v hv]
  exact hG v

lemma cycleAtom_ball_stays {n : ℕ} {M G : Graph n} (hG:DegTwo G)
    (hm:OCycle M) (hMG:M⊆G) {a : Vtx n} (ha:a∈osupp M) :
    ∀ r, oball G a r ⊆ osupp M := by
  intro r; induction r with
  | zero => simpa [oball] using ha
  | succ r ih =>
    apply Finset.union_subset ih
    intro v hv
    obtain ⟨u,hu,huv⟩:=Finset.mem_biUnion.mp hv
    rw [←cycleAtom_has_all_neighbors hG hm hMG (ih hu)] at huv
    exact osupp_of_adj (Finset.mem_filter.mp huv).2

lemma cycleAtom_supp_subset_of_overlap {n : ℕ} {M J G : Graph n} (hG:DegTwo G)
    (hM:OCycle M) (hJ:OCycle J) (hMG:M⊆G) (hJG:J⊆G) (a:Vtx n)
    (ha:a∈osupp M) (ha':a∈osupp J) : osupp M⊆osupp J := by
  intro v hv
  obtain ⟨r,hr⟩:=hM.connected a ha v hv
  exact cycleAtom_ball_stays hG hJ hJG ha' r (osc_ball_subgraph hMG a r hr)

lemma cycleAtom_subset_of_overlap {n : ℕ} {M J G : Graph n} (hG:DegTwo G)
    (hM:OCycle M) (hJ:OCycle J) (hMG:M⊆G) (hJG:J⊆G) (a:Vtx n)
    (ha:a∈osupp M) (ha':a∈osupp J) : M⊆J := by
  intro e he
  have h1:=osupp_fst he
  have h2:=cycleAtom_supp_subset_of_overlap hG hM hJ hMG hJG a ha ha' h1
  have h3:=mem_neighbors.mpr (graph_mem_adj hM.valid he)
  rw [cycleAtom_has_all_neighbors hG hM hMG h1,←cycleAtom_has_all_neighbors hG hJ hJG h2] at h3
  have h4:edge e.1 e.2∈J := (mem_neighbors.mp h3).2
  rwa [edge_of_le (hM.valid e he).le] at h4

theorem cycleAtom_eq_of_common_vertex {n : ℕ} {M J G : Graph n} (hG:DegTwo G)
    (hM:OCycle M) (hJ:OCycle J) (hMG:M⊆G) (hJG:J⊆G) (a:Vtx n)
    (ha:a∈osupp M) (ha':a∈osupp J) : M=J :=
  Finset.Subset.antisymm (cycleAtom_subset_of_overlap hG hM hJ hMG hJG a ha ha')
    (cycleAtom_subset_of_overlap hG hJ hM hJG hMG a ha' ha)

noncomputable def cycleAtoms {n : ℕ} (G : Graph n) : Finset (Graph n) :=
  G.powerset.filter fun M=>OCycle M

@[simp] lemma mem_cycleAtoms {n : ℕ} {M G : Graph n} : M∈cycleAtoms G ↔ M⊆G ∧ OCycle M := by
  classical
  simp [cycleAtoms]

lemma cycleAtoms_card {n : ℕ} {G : Graph n} (hg:DegTwo G) : (cycleAtoms G).card≤n := by
  classical
  let f : (cycleAtoms G) → Fin n := fun M=>(cycleAtom_support_nonempty (mem_cycleAtoms.mp M.2).2).choose
  have hf (M:(cycleAtoms G)) : f M∈osupp M.val := (cycleAtom_support_nonempty (mem_cycleAtoms.mp M.2).2).choose_spec
  have hi : Function.Injective f := by
    intro M J he
    apply Subtype.ext
    exact cycleAtom_eq_of_common_vertex hg (mem_cycleAtoms.mp M.2).2 (mem_cycleAtoms.mp J.2).2
      (mem_cycleAtoms.mp M.2).1 (mem_cycleAtoms.mp J.2).1 (f M) (hf M) (he ▸ hf J)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hi


/-- All labelled cycle subgraphs of the row at one prescribed length.
In a host of maximum degree two these are precisely the cycle components. -/
noncomputable def cycleAtomsAt {n:ℕ} (G:Graph n) (ell:ℕ) : Finset (Graph n) :=
  (cycleAtoms G).filter fun C=>(osupp C).card=ell

@[simp] theorem mem_cycleAtomsAt {n k:ℕ} {G C:Graph n} :
    C∈cycleAtomsAt G k ↔ C⊆G ∧ OCycle C ∧ (osupp C).card=k :=by
  classical
  simp [cycleAtomsAt,and_assoc]

lemma cycleAtoms_inter {n:ℕ} (G H:Graph n) :
    cycleAtoms (G∩H)=cycleAtoms G∩cycleAtoms H :=by
  ext C
  simp only [mem_cycleAtoms,mem_inter,Finset.subset_inter_iff]
  tauto

lemma cycleAtomsAt_inter {n:ℕ} (G H:Graph n) (k:ℕ) :
    cycleAtomsAt (G∩H) k=cycleAtomsAt G k∩cycleAtomsAt H k :=by
  ext C
  simp only [mem_cycleAtomsAt,mem_inter,Finset.subset_inter_iff]
  tauto

def CycleCovered {n:ℕ} (K:Graph n) : Prop :=
  ∀ e∈K,∃ C:Graph n,C∈cycleAtoms K ∧ e∈C

lemma cycleAtoms_cross_edge {n:ℕ} {G H C D:Graph n} (hg:DegTwo G) (hh:DegTwo H)
    (ht:CycleCovered (G∩H)) (hc:C∈cycleAtoms G) (hd:D∈cycleAtoms H)
    {e:Edge n} (he:e∈C) (he':e∈D) : C=D :=by
  have hG:=mem_cycleAtoms.mp hc
  have hH:=mem_cycleAtoms.mp hd
  obtain ⟨J,hJ,hej⟩:=ht e (mem_inter.mpr ⟨hG.1 he,hH.1 he'⟩)
  rw [cycleAtoms_inter] at hJ
  obtain ⟨hjG,hjH⟩:=mem_inter.mp hJ
  have jg:=mem_cycleAtoms.mp hjG
  have jh:=mem_cycleAtoms.mp hjH
  exact (cycleAtom_eq_of_common_vertex hg hG.2 jg.2 hG.1 jg.1 e.1
    (osupp_fst he) (osupp_fst hej)).trans
   ((cycleAtom_eq_of_common_vertex hh jh.2 hH.2 jh.1 hH.1 e.1
    (osupp_fst hej) (osupp_fst he')))

theorem all_cycle_atoms_card {n:ℕ} {F:Finset (Graph n)}
    (hD:∀G∈F,DegTwo G)
    (hC:∀G∈F,∀H∈F,G≠H→CycleCovered (G∩H)) :
    (F.biUnion cycleAtoms).card≤n*n :=by
  classical
  let A:=F.biUnion cycleAtoms
  have non (C:A) : C.val.Nonempty :=by
    obtain ⟨G,_,hg⟩:=mem_biUnion.mp C.2
    exact (mem_cycleAtoms.mp hg).2.nonempty
  let f:A→Edge n:=fun C=>(non C).choose
  have hf (C:A) : f C∈C.val :=(non C).choose_spec
  have hi:Function.Injective f:=by
    rintro C D h
    apply Subtype.ext
    obtain ⟨G,hG,hCG⟩:=mem_biUnion.mp C.2
    obtain ⟨H,hH,hDH⟩:=mem_biUnion.mp D.2
    have hd:f C∈D.val:=h ▸ hf D
    by_cases he:G=H
    · subst H
      have hc:=mem_cycleAtoms.mp hCG
      have hd':=mem_cycleAtoms.mp hDH
      exact cycleAtom_eq_of_common_vertex (hD _ hG) hc.2 hd'.2 hc.1 hd'.1 (f C).1
        (osupp_fst (hf C)) (osupp_fst hd)
    · exact cycleAtoms_cross_edge (hD _ hG) (hD _ hH) (hC _ hG _ hH he) hCG hDH (hf C) hd
  simpa only [Fintype.card_coe,Edge,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

end SSGraphIntersections
#print axioms SSGraphIntersections.all_cycle_atoms_card
