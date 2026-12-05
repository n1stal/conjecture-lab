module
public import SSOscRelabelBase
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma oscMap_deg {n m:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) (a:Vtx n) :
    deg (oscMap f G) (f a)=deg G a := embedded_degree (oscMap_embedded f h) a

lemma oscMap_card_supp {n m:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) :
    (osupp (oscMap f G)).card=(osupp G).card :=by
  rw [oscMap_osupp f h,card_image_of_injective _ f.injective]

lemma oscMap_marker_iff {n m:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) :
    OMarker (oscMap f G) ↔ OMarker G :=by
  constructor
  · intro p
    have hs:=oscMap_osupp f h
    refine ⟨h,?_,?_,?_⟩
    · obtain ⟨e,he⟩:=p.nonempty
      obtain ⟨a,ha,_⟩:=mem_image.mp he; exact ⟨a,ha⟩
    · intro v hv
      rw [←oscMap_deg f h]
      exact p.regular _ (by rw [hs];exact mem_image_of_mem _ hv)
    · intro a ha b hb
      obtain ⟨r,hr⟩:=p.connected (f a) (by rw [hs];exact mem_image_of_mem _ ha)
        (f b) (by rw [hs];exact mem_image_of_mem _ hb)
      rw [oscMap_oball f h] at hr
      obtain ⟨v,hv,he⟩:=mem_image.mp hr
      exact ⟨r,(f.injective he) ▸ hv⟩
  · intro p
    refine ⟨oscMap_valid f h,?_,?_,?_⟩
    · obtain ⟨e,he⟩:=p.nonempty
      exact ⟨_,mem_image_of_mem _ he⟩
    · intro v hv
      rw [oscMap_osupp f h] at hv
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hv
      rw [oscMap_deg f h];exact p.regular _ ha
    · intro v hv w hw
      rw [oscMap_osupp f h] at hv hw
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hv
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hw
      obtain ⟨r,hr⟩:=p.connected _ ha _ hb
      exact ⟨r,by rw [oscMap_oball f h];exact mem_image_of_mem _ hr⟩

lemma oscMap_eq_iff {n m:ℕ} (f:Vtx n ↪ Vtx m) {A B:Graph n} (hA:Valid A) (hB:Valid B) :
    oscMap f A=oscMap f B ↔ A=B :=by
  refine ⟨fun he=>graph_eq_of_adj hA hB (fun u v=>?_),congrArg _⟩
  rw [←embedded_adj (oscMap_embedded f hA) u v, he,embedded_adj (oscMap_embedded f hB)]

lemma oscMap_transfer {n m t:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} (lev:OscLevel t G) :
    OscLevel t (oscMap f G) :=by
  have h:=lev.valid
  obtain ⟨M,hMG,hm,hc,hu⟩:=lev.marker
  refine ⟨oscMap_valid f h,?_,(oscMap_card_supp f h).trans lev.vertices,?_,?_,?_⟩
  · exact embedded_deg_bound (oscMap_embedded f h) lev.bounded
  · refine ⟨oscMap f M,image_subset_image hMG,(oscMap_marker_iff f hm.valid).mpr hm,
      (oscMap_card_supp f hm.valid).trans hc,?_⟩
    intro J hJ hJM
    obtain ⟨I,hI,rfl⟩:=oscMap_pull_subset f hJ
    have hv : Valid I := fun e he=>h e (hI he)
    exact congrArg _ (hu _ hI ((oscMap_marker_iff f hv).mp hJM))
  · obtain ⟨a,b,hh⟩:=lev.cover
    refine ⟨f a,f b,?_⟩
    rw [oscMap_osupp f h,oscMap_oball f h,oscMap_oball f h]
    intro v hv
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
    rcases mem_union.mp (hh hw) with h₁|h₂
    · exact mem_union_left _ (mem_image_of_mem _ h₁)
    · exact mem_union_right _ (mem_image_of_mem _ h₂)
  · rw [oscMap_card f h];exact lev.sizes

lemma oscMap_outside_ball {n m:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G)
    {x:Vtx m} (hx:¬∃v,f v=x) (r:ℕ) : oball (oscMap f G) x r={x} :=by
  have hzero : neighbors (oscMap f G) x=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨u,_,hu,_,_⟩:=(oscMap_embedded f h _ _).mp (mem_neighbors.mp hv)
    exact hx ⟨u,hu⟩
  induction r with
  | zero => rfl
  | succ r ih => simp [oball,ih,hzero]

lemma oscMap_level_iff {n m t:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) :
    OscLevel t (oscMap f G) ↔ OscLevel t G :=by
  refine ⟨?_,oscMap_transfer f⟩
  intro lev
  obtain ⟨M,hMG,mark,cardM,uniq⟩:=lev.marker
  obtain ⟨I,hI,rfl⟩:=oscMap_pull_subset f hMG
  have hiV:Valid I:=fun e he=>h e (hI he)
  have him:=(oscMap_marker_iff f hiV).mp mark
  obtain ⟨e,he⟩:=him.nonempty
  let v₀:=e.1
  refine ⟨h,?_,(oscMap_card_supp f h).symm.trans lev.vertices,?_,?_,?_⟩
  · intro v;rw [←oscMap_deg f h];exact lev.bounded _
  · refine ⟨I,hI,him,(oscMap_card_supp f hiV).symm.trans cardM,?_⟩
    intro J hJ hJM
    apply (oscMap_eq_iff f hJM.valid hiV).mp
    exact uniq _ (image_subset_image hJ) ((oscMap_marker_iff f hJM.valid).mpr hJM)
  · obtain ⟨a,b,hh⟩:=lev.cover
    have hc (x:Vtx m) : ∃y:Vtx n, ∀z:Vtx n, f z∈oball (oscMap f G) x (2*t) → z∈oball G y (2*t) :=by
      by_cases hf:∃y,f y=x
      · obtain ⟨y,rfl⟩:=hf
        refine ⟨y,?_⟩
        intro z hz
        rw [oscMap_oball f h] at hz
        obtain ⟨u,hu,heq⟩:=mem_image.mp hz
        exact (f.injective heq) ▸ hu
      · refine ⟨v₀,?_⟩
        intro z hz
        rw [oscMap_outside_ball f h hf] at hz
        exact (hf ⟨z,mem_singleton.mp hz⟩).elim
    obtain ⟨a',ha⟩:=hc a
    obtain ⟨b',hb⟩:=hc b
    refine ⟨a',b',?_⟩
    intro z hz
    have hz':f z∈osupp (oscMap f G):=by rw [oscMap_osupp f h];exact mem_image_of_mem _ hz
    rcases mem_union.mp (hh hz') with h₁|h₂
    · exact mem_union_left _ (ha _ h₁)
    · exact mem_union_right _ (hb _ h₂)
  · rw [←oscMap_card f h];exact lev.sizes

/-- Both directions: arbitrary injective relabelling and insertion/deletion
of any number of isolated ambient vertices leave the class unchanged. -/
theorem osc_target_isomorphic {n m:ℕ} (L:Set ℕ) (f:Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) :
    OscTarget L (oscMap f G) ↔ OscTarget L G :=by
  constructor
  · rintro ⟨t,ht,hlev⟩;exact ⟨t,ht,(oscMap_level_iff f h).mp hlev⟩
  · rintro ⟨t,ht,hlev⟩;exact ⟨t,ht,oscMap_transfer f hlev⟩

end SSGraphIntersections
#print axioms SSGraphIntersections.osc_target_isomorphic
