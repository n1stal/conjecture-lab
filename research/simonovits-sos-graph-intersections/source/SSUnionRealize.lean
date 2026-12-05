module
public import SSUnionRigidity

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

/-- Complete actual simple graph of a native pattern under an injective
placement in the labelled host. -/
noncomputable def realize {q n : ℕ} (e : Node q ↪ Vtx n) (T : Finset (Slot q)) : Graph n :=
  (univ.filter (fun ab : Node q×Node q=>NativeRel T ab.1 ab.2)).image
    (fun ab=>edge (e ab.1) (e ab.2))

lemma realize_valid {q n : ℕ} (e : Node q ↪ Vtx n) (T : Finset (Slot q)) : Valid (realize e T) := by
  classical
  intro a ha
  obtain ⟨⟨u,v⟩,huv,rfl⟩:=mem_image.mp ha
  have hr:NativeRel T u v := (mem_filter.mp huv).2
  have hne : e u≠e v := by
    intro he
    have hh:=e.injective he
    subst v
    exact nativeRel_irrefl T u hr
  rcases lt_or_gt_of_ne hne with h|h
  · rw [edge_of_le h.le]
    exact h
  · rw [edge_comm,edge_of_le h.le]
    exact h

lemma realize_embedded {q n : ℕ} (e : Node q ↪ Vtx n) (T : Finset (Slot q)) :
    Embedded (realize e T) e (NativeRel T) := by
  classical
  intro u v
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩:=mem_image.mp h.2
    have hr:NativeRel T a b := (mem_filter.mp hab).2
    rcases edge_eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨a,b,h₁,h₂,hr⟩
    · exact ⟨b,a,h₂,h₁,nativeRel_symm hr⟩
  · rintro ⟨a,b,rfl,rfl,hr⟩
    have hn:e a≠e b := by intro hh;have he:=e.injective hh;subst b;exact nativeRel_irrefl T a hr
    exact ⟨hn,mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩⟩

lemma realize_mono {q n : ℕ} (e : Node q ↪ Vtx n) {T U : Finset (Slot q)} (h:T⊆U) :
    realize e T⊆realize e U := by
  classical
  intro a ha
  obtain ⟨ab,hab,rfl⟩:=mem_image.mp ha
  exact mem_image.mpr ⟨ab,mem_filter.mpr ⟨mem_univ _,nativeRel_mono h (mem_filter.mp hab).2⟩,rfl⟩

lemma nativeRel_inter {q : ℕ} (T U : Finset (Slot q)) (a b : Node q) :
    NativeRel (T∩U) a b ↔ NativeRel T a b ∧ NativeRel U a b := by
  cases a <;> cases b <;> simp only [NativeRel,mem_inter] <;> tauto

lemma realize_inter {q n : ℕ} (e : Node q ↪ Vtx n) (T U : Finset (Slot q)) :
    realize e T∩realize e U=realize e (T∩U) := by
  apply graph_eq_of_adj (valid_inter (realize_valid e T)) (realize_valid e _)
  intro u v
  rw [adj_inter]
  constructor
  · rintro ⟨hT,hU⟩
    obtain ⟨a,b,ha,hb,hr⟩:=(realize_embedded e T _ _).mp hT
    obtain ⟨c,d,hc,hd,hr'⟩:=(realize_embedded e U _ _).mp hU
    have hac:=e.injective (ha.trans hc.symm)
    have hbd:=e.injective (hb.trans hd.symm)
    subst c;subst d
    exact (realize_embedded e (T∩U) _ _).mpr ⟨a,b,ha,hb,(nativeRel_inter T U a b).mpr ⟨hr,hr'⟩⟩
  · intro ha
    obtain ⟨a,b,ha,hb,hr⟩:=(realize_embedded e (T∩U) _ _).mp ha
    obtain ⟨hT,hU⟩:=(nativeRel_inter T U a b).mp hr
    exact ⟨(realize_embedded e T _ _).mpr ⟨a,b,ha,hb,hT⟩,
      (realize_embedded e U _ _).mpr ⟨a,b,ha,hb,hU⟩⟩

/-- Canonical actual host edge associated to a native optional slot. -/
def evenPort {q : ℕ} (i : Slot q) : Port q := ⟨2*i.val,by have:=i.isLt;omega⟩
def oddPort {q : ℕ} (i : Slot q) : Port q := ⟨2*i.val+1,by have:=i.isLt;omega⟩
def slotEdge {q n : ℕ} (e : Node q ↪ Vtx n) (i : Slot q) : Edge n :=
  edge (e (Sum.inr (evenPort i))) (e (Sum.inr (oddPort i)))

lemma slotEdge_injective {q n : ℕ} (e : Node q ↪ Vtx n) : Function.Injective (slotEdge e) := by
  intro i j he
  rcases edge_eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hh:=congrArg Fin.val (Sum.inr.inj (e.injective ha))
    change 2*i.val=2*j.val at hh
    exact Fin.ext (by omega)
  · have hh:=congrArg Fin.val (Sum.inr.inj (e.injective ha))
    change 2*i.val=2*j.val+1 at hh
    omega

lemma native_slot_rel {q : ℕ} {T : Finset (Slot q)} {i : Slot q} (hi:i∈T) :
    NativeRel T (Sum.inr (evenPort i)) (Sum.inr (oddPort i)) := by
  have hne : evenPort i≠oddPort i := by intro he;have h:=congrArg Fin.val he;dsimp [evenPort,oddPort] at h;omega
  have he : slotOf (evenPort i)=i := Fin.ext (by dsimp [slotOf,evenPort];omega)
  have ho : slotOf (oddPort i)=i := Fin.ext (by dsimp [slotOf,oddPort];omega)
  exact ⟨hne,he.trans ho.symm,by rwa [he]⟩

lemma port_rel_orientation {q : ℕ} {T : Finset (Slot q)} {p r : Port q}
    (h : NativeRel T (Sum.inr p) (Sum.inr r)) :
    ∃ i∈T,(p=evenPort i ∧ r=oddPort i)∨(r=evenPort i ∧ p=oddPort i) := by
  let i:=slotOf p
  have hi:i∈T := h.2.2
  have hh:=congrArg Fin.val h.2.1
  change p.val/2=r.val/2 at hh
  have hne:p.val≠r.val := fun he=>h.1 (Fin.ext he)
  refine ⟨i,hi,?_⟩
  by_cases hp:p.val%2=0
  · left
    constructor <;> apply Fin.ext
    · dsimp [i,slotOf,evenPort];omega
    · dsimp [i,slotOf,oddPort];omega
  · right
    constructor <;> apply Fin.ext
    · dsimp [i,slotOf,evenPort];omega
    · dsimp [i,slotOf,oddPort];omega

noncomputable def backbone {q n : ℕ} (e : Node q ↪ Vtx n) : Graph n := realize e ∅

lemma realize_split {q n : ℕ} (e : Node q ↪ Vtx n) (T : Finset (Slot q)) :
    realize e T=backbone e∪T.image (slotEdge e) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨⟨u,v⟩,huv,rfl⟩:=mem_image.mp ha
    have hr:NativeRel T u v := (mem_filter.mp huv).2
    cases u with
    | inl c =>
      apply mem_union.mpr
      left
      apply mem_image.mpr
      refine ⟨(Sum.inl c,v),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      cases v <;> exact hr
    | inr p =>
      cases v with
      | inl c =>
        exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(Sum.inr p,Sum.inl c),mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩))
      | inr r =>
        obtain ⟨i,hi,hor⟩:=port_rel_orientation hr
        apply mem_union.mpr
        right
        rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact mem_image.mpr ⟨i,hi,rfl⟩
        · exact mem_image.mpr ⟨i,hi,edge_comm _ _⟩
  · intro ha
    rcases mem_union.mp ha with hb|hs
    · exact realize_mono e (empty_subset T) hb
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
      exact mem_image.mpr ⟨(Sum.inr (evenPort i),Sum.inr (oddPort i)),
        mem_filter.mpr ⟨mem_univ _,native_slot_rel hi⟩,rfl⟩

lemma backbone_slot_disjoint {q n : ℕ} (e : Node q ↪ Vtx n) (i : Slot q) : slotEdge e i∉backbone e := by
  classical
  intro h
  have ha:=graph_mem_adj (realize_valid e ∅) h
  have hne : e (Sum.inr (evenPort i))≠e (Sum.inr (oddPort i)) := by
    intro he
    have hh:=congrArg Fin.val (Sum.inr.inj (e.injective he))
    change 2*i.val=2*i.val+1 at hh
    omega
  have hadj : adj (realize e ∅) (e (Sum.inr (evenPort i))) (e (Sum.inr (oddPort i))) := ⟨hne,h⟩
  have hr:NativeRel ∅ (Sum.inr (evenPort i)) (Sum.inr (oddPort i)) :=
    (embedded_adj (realize_embedded e ∅) _ _).mp hadj
  exact Finset.notMem_empty _ hr.2.2

lemma realize_injective {q n : ℕ} (e : Node q ↪ Vtx n) : Function.Injective (realize e) := by
  classical
  intro T U he
  ext i
  have hmem (V : Finset (Slot q)) : slotEdge e i∈realize e V↔i∈V := by
    rw [realize_split,mem_union]
    simp only [backbone_slot_disjoint,false_or,mem_image]
    constructor
    · rintro ⟨j,hj,h⟩
      rwa [(slotEdge_injective e h)] at hj
    · exact fun hi=>⟨i,hi,rfl⟩
  rw [←hmem T,←hmem U,he]

/-- Actual edges incident with the recovered core are exactly the
backbone; this is independent of the optional port matching. -/
lemma backbone_adj_iff {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) (hdeg : ∀v,deg G v≤3)
    (u v : Vtx n) : adj (backbone e) u v ↔ adj G u v ∧ (u∈coreImage e∨v∈coreImage e) := by
  classical
  constructor
  · intro h
    obtain ⟨a,b,rfl,rfl,hr⟩:=(realize_embedded e ∅ _ _).mp h
    refine ⟨hcopy _ _ (nativeRel_mono (empty_subset T) hr),?_⟩
    cases a with
    | inl c => exact Or.inl (mem_coreImage.mpr ⟨c,rfl⟩)
    | inr p =>
      cases b with
      | inl c => exact Or.inr (mem_coreImage.mpr ⟨c,rfl⟩)
      | inr r => exact (Finset.notMem_empty _ hr.2.2).elim
  · rintro ⟨h,hcore⟩
    rcases hcore with hu|hv
    · obtain ⟨c,rfl⟩:=mem_coreImage.mp hu
      obtain ⟨w,hw,rfl⟩:=(actual_core_neighbor_iff hcopy hdeg).mp h
      apply (embedded_adj (realize_embedded e ∅) _ _).mpr
      cases w <;> exact hw
    · obtain ⟨c,rfl⟩:=mem_coreImage.mp hv
      obtain ⟨w,hw,rfl⟩:=(actual_core_neighbor_iff hcopy hdeg).mp (adj_symm h)
      apply adj_symm
      apply (embedded_adj (realize_embedded e ∅) _ _).mpr
      cases w <;> exact hw

lemma common_core_backbone {q r n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {d : Node r ↪ Vtx n} {T : Finset (Slot q)} {U : Finset (Slot r)}
    (he : ContainsCopy G e T) (hd : ContainsCopy G d U) (hdeg : ∀v,deg G v≤3)
    (h : coreImage e=coreImage d) : backbone e=backbone d := by
  apply graph_eq_of_adj (realize_valid e ∅) (realize_valid d ∅)
  intro a b
  change adj (backbone e) a b ↔ adj (backbone d) a b
  rw [backbone_adj_iff he hdeg,backbone_adj_iff hd hdeg,h]

lemma common_core_slotEdge {q n : ℕ} {G : Graph n} {e d : Node q ↪ Vtx n}
    {T U : Finset (Slot q)} (he : ContainsCopy G e T) (hd : ContainsCopy G d U)
    (hdeg : ∀v,deg G v≤3) (h : coreImage e=coreImage d) (i : Slot q) : slotEdge e i=slotEdge d i := by
  unfold slotEdge
  rw [common_core_labels he hd hdeg h,common_core_labels he hd hdeg h]

/-- Images under the same recovered core and same scale produce the
same labelled graph for every fixed optional-label subset. -/
lemma common_core_realize {q n : ℕ} {G : Graph n} {e d : Node q ↪ Vtx n}
    {T U : Finset (Slot q)} (he : ContainsCopy G e T) (hd : ContainsCopy G d U)
    (hdeg : ∀v,deg G v≤3) (h : coreImage e=coreImage d) (V : Finset (Slot q)) : realize e V=realize d V := by
  rw [realize_split,realize_split,common_core_backbone he hd hdeg h]
  congr 1
  apply Finset.image_congr
  intro i hi
  exact common_core_slotEdge he hd hdeg h i

lemma embedded_eq_realize {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hval : Valid G) (h : Embedded G e (NativeRel T)) : G=realize e T := by
  apply graph_eq_of_adj hval (realize_valid e T)
  intro a b
  exact (h a b).trans (realize_embedded e T a b).symm

lemma realize_subset_of_copy {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (hcopy : ContainsCopy G e T) : realize e T⊆G := by
  classical
  intro a ha
  obtain ⟨⟨u,v⟩,huv,rfl⟩:=mem_image.mp ha
  exact (hcopy _ _ (mem_filter.mp huv).2).2

lemma triangle_mem_core_of_embedded {q n : ℕ} {G : Graph n} {e : Node q ↪ Vtx n}
    {T : Finset (Slot q)} (h : Embedded G e (NativeRel T)) {v : Vtx n}
    (ht : TriangleAt G v) : v∈coreImage e := by
  classical
  have hc : ContainsCopy G e T := embedded_contains_copy h (fun _ hh=>hh)
  have hb := embedded_deg_bound h (native_degree_bound T)
  obtain ⟨a,b,hva,hvb,hab⟩:=ht
  obtain ⟨u,w,hu,hw,hn⟩:=(h _ _).mp hva
  cases u with
  | inl c => exact mem_coreImage.mpr ⟨c,hu⟩
  | inr p =>
    apply (port_not_triangle hc hb p).elim
    rw [hu]
    exact ⟨a,b,hva,hvb,hab⟩

noncomputable def slotsOf {q n : ℕ} (e : Node q ↪ Vtx n) (G : Graph n) : Finset (Slot q) :=
  univ.filter (fun i=>slotEdge e i∈G)

lemma realize_slots_of {q n : ℕ} (e : Node q ↪ Vtx n) (G : Graph n)
    (hbase : backbone e⊆G) (hfull : G⊆realize e univ) : G=realize e (slotsOf e G) := by
  classical
  rw [realize_split]
  ext a
  constructor
  · intro ha
    have hb := hfull ha
    rw [realize_split,mem_union] at hb
    rcases hb with hb|hb
    · exact mem_union.mpr (Or.inl hb)
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp hb
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩))
  · intro ha
    rcases mem_union.mp ha with hb|hb
    · exact hbase hb
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp hb
      exact (mem_filter.mp hi).2

end UnionCounterexample
end SSGraphIntersections
