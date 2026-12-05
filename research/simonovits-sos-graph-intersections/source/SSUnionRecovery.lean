module
public import SSUnionBackbone

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

/-- Actual subgraph containment by placement; unlike Embedded this does
not forbid additional edges in the ambient graph. -/
def ContainsCopy {q n : ℕ} (G : Graph n) (e : Node q ↪ Vtx n)
    (T : Finset (Slot q)) : Prop :=
  ∀ a b,NativeRel T a b→adj G (e a) (e b)

lemma embedded_contains_copy {q n : ℕ} {G H : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (h : Embedded H e (NativeRel T)) (hsub : H⊆G) : ContainsCopy G e T :=
  fun a b hr=>adj_mono hsub ((embedded_adj h a b).mpr hr)

noncomputable def coreImage {q n : ℕ} (e : Node q ↪ Vtx n) : Finset (Vtx n) :=
  univ.image (fun c : Core q=>e (Sum.inl c))

noncomputable def portImage {q n : ℕ} (e : Node q ↪ Vtx n) : Finset (Vtx n) :=
  univ.image (fun p : Port q=>e (Sum.inr p))

lemma mem_coreImage {q n : ℕ} {e : Node q ↪ Vtx n} {v : Vtx n} :
    v∈coreImage e ↔ ∃ c : Core q,e (Sum.inl c)=v := by
  classical
  simp [coreImage]

lemma mem_portImage {q n : ℕ} {e : Node q ↪ Vtx n} {v : Vtx n} :
    v∈portImage e ↔ ∃ p : Port q,e (Sum.inr p)=v := by
  classical
  simp [portImage]

lemma coreImage_card {q n : ℕ} (e : Node q ↪ Vtx n) : (coreImage e).card=3*(4*q+6) := by
  classical
  unfold coreImage
  rw [card_image_of_injective]
  · simp [Nat.mul_comm]
  · exact fun a b h=>Sum.inl.inj (e.injective h)

lemma coreImage_port_disjoint {q n : ℕ} (e : Node q ↪ Vtx n) (p : Port q) :
    e (Sum.inr p)∉coreImage e := by
  intro h
  obtain ⟨c,hc⟩:=mem_coreImage.mp h
  have hh:=e.injective hc
  cases hh

lemma actual_core_neighbors {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    (c : Core q) : neighbors G (e (Sum.inl c))=(coreNbors c).image e := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hz
    exact mem_neighbors.mpr (hcopy _ _ (mem_coreNbors.mp hw))
  · rw [card_image_of_injective _ e.injective,coreNbors_card]
    exact hdeg _

lemma actual_core_neighbor_iff {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    {c : Core q} {v : Vtx n} :
    adj G (e (Sum.inl c)) v ↔ ∃ w : Node q,NativeRel T (Sum.inl c) w ∧ e w=v := by
  classical
  rw [←mem_neighbors,actual_core_neighbors hcopy hdeg]
  constructor
  · intro hv
    obtain ⟨w,hw,he⟩:=mem_image.mp hv
    exact ⟨w,mem_coreNbors.mp hw,he⟩
  · rintro ⟨w,hw,he⟩
    exact mem_image.mpr ⟨w,mem_coreNbors.mpr hw,he⟩

lemma actual_core_adj_iff {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    (c : Core q) (w : Node q) :
    adj G (e (Sum.inl c)) (e w) ↔ NativeRel T (Sum.inl c) w := by
  constructor
  · intro ha
    obtain ⟨z,hz,he⟩:=(actual_core_neighbor_iff hcopy hdeg).mp ha
    simpa [e.injective he] using hz
  · exact hcopy _ _

/-- An actual vertex belongs to at least one triangle. -/
def TriangleAt {n : ℕ} (G : Graph n) (v : Vtx n) : Prop :=
  ∃ a b,adj G v a ∧ adj G v b ∧ adj G a b

lemma core_triangle {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (c : Core q) :
    TriangleAt G (e (Sum.inl c)) := by
  let j : Fin 3:=⟨(c.2.val+1)%3,by omega⟩
  let k : Fin 3:=⟨(c.2.val+2)%3,by omega⟩
  have hj:c.2≠j := by
    intro he
    have hv:=congrArg Fin.val he
    have hc:=c.2.isLt
    dsimp [j] at hv;omega
  have hk:c.2≠k := by
    intro he
    have hv:=congrArg Fin.val he
    have hc:=c.2.isLt
    dsimp [k] at hv;omega
  have hjk:j≠k := by
    intro he
    have hv:=congrArg Fin.val he
    dsimp [j,k] at hv;omega
  exact ⟨e (Sum.inl (c.1,j)),e (Sum.inl (c.1,k)),
    hcopy _ _ (Or.inl ⟨rfl,hj⟩),hcopy _ _ (Or.inl ⟨rfl,hk⟩),
    hcopy _ _ (Or.inl ⟨rfl,hjk⟩)⟩

lemma attached_core_eq {q : ℕ} {c d : Core q} {p : Port q}
    (hc : external c=Sum.inr p) (hd : external d=Sum.inr p) (he : c.1=d.1) : c=d := by
  rcases external_port.mp hc with rfl|rfl <;> rcases external_port.mp hd with rfl|rfl
  · rfl
  · exact (left_right_index_ne p he).elim
  · exact (left_right_index_ne p he.symm).elim
  · rfl

lemma port_no_triangle_through_core {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    {c : Core q} {p : Port q} (hc:external c=Sum.inr p) {z : Vtx n}
    (ha : adj G (e (Sum.inl c)) z) (hb : adj G (e (Sum.inr p)) z) : False := by
  obtain ⟨w,hw,he⟩:=(actual_core_neighbor_iff hcopy hdeg).mp ha
  cases w with
  | inl d =>
    have hr : c.1=d.1 ∧ c.2≠d.2 := by
      rcases hw with hr|hr
      · exact hr
      · rw [hc] at hr
        cases hr
    have hdd : adj G (e (Sum.inl d)) (e (Sum.inr p)) := by rw [he];exact adj_symm hb
    have hdp : external d=Sum.inr p := (actual_core_adj_iff hcopy hdeg d _).mp hdd
    exact hr.2 (congrArg Prod.snd (attached_core_eq hc hdp hr.1))
  | inr r =>
    change external c=Sum.inr r at hw
    have hr : p=r := Sum.inr.inj (hc.symm.trans hw)
    exact hb.1 (by rw [←he,hr])

lemma port_not_triangle {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    (p : Port q) : ¬ TriangleAt G (e (Sum.inr p)) := by
  classical
  rintro ⟨a,b,ha,hb,hab⟩
  let x:=e (Sum.inl (leftCore p))
  let y:=e (Sum.inl (rightCore p))
  have hx : adj G (e (Sum.inr p)) x := hcopy _ _ (external_port.mpr (Or.inl rfl))
  have hy : adj G (e (Sum.inr p)) y := hcopy _ _ (external_port.mpr (Or.inr rfl))
  have hxy : x≠y := fun he=>left_right_index_ne p (congrArg Prod.fst (Sum.inl.inj (e.injective he)))
  by_cases hax:a=x
  · exact port_no_triangle_through_core hcopy hdeg (external_port.mpr (Or.inl rfl)) (by change adj G x b;rwa [←hax]) hb
  by_cases hay:a=y
  · exact port_no_triangle_through_core hcopy hdeg (external_port.mpr (Or.inr rfl)) (by change adj G y b;rwa [←hay]) hb
  by_cases hbx:b=x
  · exact port_no_triangle_through_core hcopy hdeg (external_port.mpr (Or.inl rfl)) (by change adj G x a;rw [←hbx];exact adj_symm hab) ha
  by_cases hby:b=y
  · exact port_no_triangle_through_core hcopy hdeg (external_port.mpr (Or.inr rfl)) (by change adj G y a;rw [←hby];exact adj_symm hab) ha
  have hsub : ({a,b,x,y}:Finset (Vtx n))⊆neighbors G (e (Sum.inr p)) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact mem_neighbors.mpr ha
    · exact mem_neighbors.mpr hb
    · exact mem_neighbors.mpr hx
    · exact mem_neighbors.mpr hy
  have hc : ({a,b,x,y}:Finset (Vtx n)).card=4 := by simp [hab.1,hax,hay,hbx,hby,hxy]
  have hh:=card_le_card hsub
  have hd:=hdeg (e (Sum.inr p))
  change (neighbors G (e (Sum.inr p))).card≤3 at hd
  omega

/-- Saturation and port exclusion: the set of core vertices is closed
under adjacency to any actual triangle vertex of the ambient graph. -/
lemma core_image_closed {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    {u v : Vtx n} (hu:u∈coreImage e) (ha:adj G u v) (ht:TriangleAt G v) : v∈coreImage e := by
  obtain ⟨c,rfl⟩:=mem_coreImage.mp hu
  obtain ⟨w,hw,rfl⟩:=(actual_core_neighbor_iff hcopy hdeg).mp ha
  cases w with
  | inl d => exact mem_coreImage.mpr ⟨d,rfl⟩
  | inr p => exact (port_not_triangle hcopy hdeg p ht).elim

/-- All native core vertices are reachable from any one core vertex
using only native core edges. Stated as closure propagation, avoiding
any implicit assumptions about ambient connectedness. -/
lemma core_propagate {q : ℕ} {T : Finset (Slot q)} (P : Core q→Prop)
    (hstart : ∃ c,P c)
    (hstep : ∀ c d, P c→NativeRel T (Sum.inl c) (Sum.inl d)→P d) : ∀ c,P c := by
  let Q (i : Fin ((4*q+6))) := ∀ j : Fin 3,P (i,j)
  have fill (i : Fin ((4*q+6))) (j : Fin 3) (hj:P (i,j)) : Q i := by
    intro k
    by_cases he:j=k
    · rwa [←he]
    · exact hstep _ _ hj (Or.inl ⟨rfl,he⟩)
  have hnext (i : Fin ((4*q+6))) (hi:i.val+1<(4*q+6)) :
      Q i ↔ Q ⟨i.val+1,hi⟩ := by
    constructor
    · intro h
      exact fill _ 1 (hstep _ _ (h 0) (native_rel_between_cliques T i hi))
    · intro h
      exact fill _ 0 (hstep _ _ (h 1) (nativeRel_symm (native_rel_between_cliques T i hi)))
  have hall : ∀ m (hm:m<(4*q+6)), Q ⟨m,hm⟩ ↔ Q ⟨0,by omega⟩ := by
    intro m
    induction m with
    | zero => intro hm;rfl
    | succ m ih =>
      intro hm
      have hh:=hnext ⟨m,by omega⟩ (by omega)
      exact hh.symm.trans (ih (by omega))
  obtain ⟨⟨i,j⟩,hij⟩:=hstart
  have hzero := (hall i.val i.isLt).mp (fill i j hij)
  rintro ⟨i',j'⟩
  exact (hall i'.val i'.isLt).mpr hzero j'

/-- Any two actual copies in one degree-three row sharing a native
core vertex have the same whole labelled core, regardless of extra
edges elsewhere in the row. -/
theorem common_core_eq {q r n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {d : Node r ↪ Vtx n} {T : Finset (Slot q)} {U : Finset (Slot r)}
    (he : ContainsCopy G e T) (hd : ContainsCopy G d U) (hdeg : ∀v,deg G v≤3)
    {v : Vtx n} (hv : v∈coreImage e) (hw : v∈coreImage d) : coreImage e=coreImage d := by
  apply Finset.Subset.antisymm
  · obtain ⟨c,hc⟩:=mem_coreImage.mp hv
    have hAll : ∀ c' : Core q,e (Sum.inl c')∈coreImage d := by
      apply core_propagate (T:=T)
      · exact ⟨c,by rwa [hc]⟩
      · intro a b ha hab
        exact core_image_closed hd hdeg ha (he _ _ hab) (core_triangle he b)
    intro z hz
    obtain ⟨c',rfl⟩:=mem_coreImage.mp hz
    exact hAll c'
  · obtain ⟨c,hc⟩:=mem_coreImage.mp hw
    have hAll : ∀ c' : Core r,d (Sum.inl c')∈coreImage e := by
      apply core_propagate (T:=U)
      · exact ⟨c,by rwa [hc]⟩
      · intro a b ha hab
        exact core_image_closed he hdeg ha (hd _ _ hab) (core_triangle hd b)
    intro z hz
    obtain ⟨c',rfl⟩:=mem_coreImage.mp hz
    exact hAll c'

lemma common_core_scale {q r n : ℕ} {e : Node q ↪ Vtx n} {d : Node r ↪ Vtx n}
    (h : coreImage e=coreImage d) : q=r := by
  have hh:=congrArg Finset.card h
  rw [coreImage_card,coreImage_card] at hh
  omega

/-- Port images are the actual noncore neighbors of the saturated core;
therefore two copies with equal core images also share the port set. -/
lemma port_image_characterization {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    {v : Vtx n} : v∈portImage e ↔ v∉coreImage e ∧ ∃ u∈coreImage e,adj G u v := by
  constructor
  · intro hv
    obtain ⟨p,rfl⟩:=mem_portImage.mp hv
    exact ⟨coreImage_port_disjoint e p,e (Sum.inl (leftCore p)),
      mem_coreImage.mpr ⟨_,rfl⟩,hcopy _ _ (external_port.mpr (Or.inl rfl))⟩
  · rintro ⟨hn,u,hu,hadj⟩
    obtain ⟨c,rfl⟩:=mem_coreImage.mp hu
    obtain ⟨w,hw,rfl⟩:=(actual_core_neighbor_iff hcopy hdeg).mp hadj
    cases w with
    | inl d => exact (hn (mem_coreImage.mpr ⟨d,rfl⟩)).elim
    | inr p => exact mem_portImage.mpr ⟨p,rfl⟩

lemma common_core_ports {q r n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {d : Node r ↪ Vtx n} {T : Finset (Slot q)} {U : Finset (Slot r)}
    (he : ContainsCopy G e T) (hd : ContainsCopy G d U) (hdeg : ∀v,deg G v≤3)
    (h : coreImage e=coreImage d) : portImage e=portImage d := by
  ext v
  rw [port_image_characterization he hdeg,port_image_characterization hd hdeg,h]

end UnionCounterexample
end SSGraphIntersections
