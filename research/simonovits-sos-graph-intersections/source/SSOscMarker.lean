module
public import SSOscBase
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma osupp_of_adj {n : ℕ} {G : Graph n} {u v : Vtx n} (h:adj G u v) : v∈osupp G := by
  rcases le_total u v with huv|hvu
  · have he:=h.2
    rw [edge_of_le huv] at he
    exact osupp_snd he
  · have he:=h.2
    rw [edge_comm,edge_of_le hvu] at he
    exact osupp_fst he

lemma marker_support_nonempty {n : ℕ} {M : Graph n} (h:OMarker M) : (osupp M).Nonempty := by
  obtain ⟨e,he⟩:=h.nonempty
  exact ⟨e.1,osupp_fst he⟩

lemma marker_has_all_neighbors {n : ℕ} {M G : Graph n} (hG:DegThree G)
    (hm:OMarker M) (hMG:M⊆G) {v : Vtx n} (hv:v∈osupp M) :
    neighbors M v=neighbors G v := by
  apply Finset.eq_of_subset_of_card_le (neighbors_mono hMG v)
  change deg G v≤deg M v
  rw [hm.regular v hv]
  exact hG v

lemma osc_ball_subgraph {n : ℕ} {G H : Graph n} (h:G⊆H) (a : Vtx n) :
    ∀ r, oball G a r⊆oball H a r := by
  intro r; induction r with
  | zero => exact Finset.Subset.rfl
  | succ r ih =>
    exact Finset.union_subset_union ih (by
      intro v hv
      obtain ⟨u,hu,huv⟩:=Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨u,ih hu,neighbors_mono h u huv⟩)

lemma marker_ball_stays {n : ℕ} {M G : Graph n} (hG:DegThree G)
    (hm:OMarker M) (hMG:M⊆G) {a : Vtx n} (ha:a∈osupp M) :
    ∀ r, oball G a r ⊆ osupp M := by
  intro r; induction r with
  | zero => simpa [oball] using ha
  | succ r ih =>
    apply Finset.union_subset ih
    intro v hv
    obtain ⟨u,hu,huv⟩:=Finset.mem_biUnion.mp hv
    rw [←marker_has_all_neighbors hG hm hMG (ih hu)] at huv
    exact osupp_of_adj (Finset.mem_filter.mp huv).2

lemma marker_supp_subset_of_overlap {n : ℕ} {M J G : Graph n} (hG:DegThree G)
    (hM:OMarker M) (hJ:OMarker J) (hMG:M⊆G) (hJG:J⊆G) (a:Vtx n)
    (ha:a∈osupp M) (ha':a∈osupp J) : osupp M⊆osupp J := by
  intro v hv
  obtain ⟨r,hr⟩:=hM.connected a ha v hv
  exact marker_ball_stays hG hJ hJG ha' r (osc_ball_subgraph hMG a r hr)

lemma marker_subset_of_overlap {n : ℕ} {M J G : Graph n} (hG:DegThree G)
    (hM:OMarker M) (hJ:OMarker J) (hMG:M⊆G) (hJG:J⊆G) (a:Vtx n)
    (ha:a∈osupp M) (ha':a∈osupp J) : M⊆J := by
  intro e he
  have h1:=osupp_fst he
  have h2:=marker_supp_subset_of_overlap hG hM hJ hMG hJG a ha ha' h1
  have h3:=mem_neighbors.mpr (graph_mem_adj hM.valid he)
  rw [marker_has_all_neighbors hG hM hMG h1,←marker_has_all_neighbors hG hJ hJG h2] at h3
  have h4:edge e.1 e.2∈J := (mem_neighbors.mp h3).2
  rwa [edge_of_le (hM.valid e he).le] at h4

theorem marker_eq_of_common_vertex {n : ℕ} {M J G : Graph n} (hG:DegThree G)
    (hM:OMarker M) (hJ:OMarker J) (hMG:M⊆G) (hJG:J⊆G) (a:Vtx n)
    (ha:a∈osupp M) (ha':a∈osupp J) : M=J :=
  Finset.Subset.antisymm (marker_subset_of_overlap hG hM hJ hMG hJG a ha ha')
    (marker_subset_of_overlap hG hJ hM hJG hMG a ha' ha)

noncomputable def markers {n : ℕ} (G : Graph n) : Finset (Graph n) :=
  G.powerset.filter fun M=>OMarker M

@[simp] lemma mem_markers {n : ℕ} {M G : Graph n} : M∈markers G ↔ M⊆G ∧ OMarker M := by
  classical
  simp [markers]

lemma markers_card {n : ℕ} {G : Graph n} (hg:DegThree G) : (markers G).card≤n := by
  classical
  let f : (markers G) → Fin n := fun M=>(marker_support_nonempty (mem_markers.mp M.2).2).choose
  have hf (M:(markers G)) : f M∈osupp M.val := (marker_support_nonempty (mem_markers.mp M.2).2).choose_spec
  have hi : Function.Injective f := by
    intro M J he
    apply Subtype.ext
    exact marker_eq_of_common_vertex hg (mem_markers.mp M.2).2 (mem_markers.mp J.2).2
      (mem_markers.mp M.2).1 (mem_markers.mp J.2).1 (f M) (hf M) (he ▸ hf J)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hi

lemma common_marker_exists {n t : ℕ} {G H : Graph n} (lev:OscLevel t (G∩H)) :
    ∃ M : Graph n, M∈markers G ∧ M∈markers H := by
  obtain ⟨M,hm,hr,_⟩:=lev.marker
  exact ⟨M,mem_markers.mpr ⟨hm.trans Finset.inter_subset_left,hr⟩,
    mem_markers.mpr ⟨hm.trans Finset.inter_subset_right,hr⟩⟩

lemma common_marker_unique {n t : ℕ} {G H A B : Graph n} (lev:OscLevel t (G∩H))
    (ha:A∈markers G) (hb:A∈markers H) (hc:B∈markers G) (hd:B∈markers H) : A=B := by
  obtain ⟨M,hM,hr,hs,hu⟩:=lev.marker
  exact (hu A (Finset.subset_inter (mem_markers.mp ha).1 (mem_markers.mp hb).1) (mem_markers.mp ha).2).trans
    (hu B (Finset.subset_inter (mem_markers.mp hc).1 (mem_markers.mp hd).1) (mem_markers.mp hc).2).symm

end SSGraphIntersections
#print axioms SSGraphIntersections.marker_eq_of_common_vertex

