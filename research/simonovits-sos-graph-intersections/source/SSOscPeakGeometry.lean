module
public import SSOscPeakBasic

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma peak_supp_iff {n : ℕ} {G : Graph n} (hv : Valid G) (a : Vtx n) :
    a∈osupp G ↔ ∃ w,adj G a w := by
  constructor
  · intro ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨e,he,hh⟩:=mem_image.mp ha
      exact ⟨e.2,hh ▸ graph_mem_adj hv he⟩
    · obtain ⟨e,he,hh⟩:=mem_image.mp ha
      exact ⟨e.1,hh ▸ adj_symm (graph_mem_adj hv he)⟩
  · rintro ⟨w,hw⟩
    rcases le_total a w with hl|hr
    · have he:=hw.2
      rw [edge_of_le hl] at he
      exact osupp_fst he
    · have he:=hw.2
      rw [edge_comm,edge_of_le hr] at he
      exact osupp_snd he

lemma peak_neighbors_union {n : ℕ} (G H : Graph n) (v : Vtx n) :
    neighbors (G∪H) v=neighbors G v∪neighbors H v := by
  ext w
  simp only [mem_neighbors,mem_union,adj]
  tauto

lemma peak_valid_union {n : ℕ} {G H : Graph n} (hG:Valid G) (hH:Valid H) :
    Valid (G∪H) := by
  intro e he
  rcases mem_union.mp he with he|he
  · exact hG e he
  · exact hH e he

lemma adj_oscMarker {b : ℕ} {hb : 0<b} {v w : Vtx (24*b)} :
    adj (oscMarker b hb) v w ↔ v.val<12*b ∧ w.val<12*b ∧
      (v.val+1=w.val ∨ w.val+1=v.val ∨
        (v.val=0 ∧ w.val+1=12*b) ∨ (w.val=0 ∧ v.val+1=12*b) ∨
        v.val+6*b=w.val ∨ w.val+6*b=v.val) := by
  rcases le_total v w with hl|hr
  · have hvw : v.val≤w.val := hl
    rw [adj,edge_of_le hl,mem_oscMarker]
    simp only [Prod.fst,Prod.snd]
    constructor
    · rintro ⟨_,h₁,h₂,h₃⟩
      rcases h₃ with h|⟨h₀,h⟩|h <;> omega
    · intro h
      have hne : v.val≠w.val := by omega
      refine ⟨fun he=>hne (congrArg Fin.val he),?_,?_,?_⟩
      · omega
      · exact h.2.1
      · omega
  · have hvw : w.val≤v.val := hr
    rw [adj,edge_comm v w,edge_of_le hr,mem_oscMarker]
    simp only [Prod.fst,Prod.snd]
    constructor
    · rintro ⟨_,h₁,h₂,h₃⟩
      rcases h₃ with h|⟨h₀,h⟩|h <;> omega
    · intro h
      have hne : v.val≠w.val := by omega
      refine ⟨fun he=>hne (congrArg Fin.val he),?_,?_,?_⟩
      · omega
      · exact h.1
      · omega

lemma adj_oscPath {b : ℕ} {v w : Vtx (24*b)} :
    adj (oscPath b) v w ↔ 12*b≤v.val ∧ 12*b≤w.val ∧
      (v.val+1=w.val ∨ w.val+1=v.val) := by
  rcases le_total v w with hl|hr
  · have hvw : v.val≤w.val := hl
    rw [adj,edge_of_le hl,mem_oscPath]
    simp only [Prod.fst,Prod.snd]
    constructor
    · rintro ⟨_,h₁,h₂⟩
      omega
    · intro h
      have hne : v.val≠w.val := by omega
      exact ⟨fun he=>hne (congrArg Fin.val he),h.1,by omega⟩
  · have hvw : w.val≤v.val := hr
    rw [adj,edge_comm v w,edge_of_le hr,mem_oscPath]
    simp only [Prod.fst,Prod.snd]
    constructor
    · rintro ⟨_,h₁,h₂⟩
      omega
    · intro h
      have hne : v.val≠w.val := by omega
      exact ⟨fun he=>hne (congrArg Fin.val he),h.2.1,by omega⟩

/-- The actual marker degree at every marker site is precisely three. -/
lemma oscMarker_regular {b : ℕ} (hb : 0<b) {v : Vtx (24*b)}
    (hv : v.val<12*b) : deg (oscMarker b hb) v=3 := by
  classical
  let p := if v.val=0 then 12*b-1 else v.val-1
  let q := if v.val+1=12*b then 0 else v.val+1
  let a := if v.val<6*b then v.val+6*b else v.val-6*b
  have hp : p<12*b := by dsimp [p]; split <;> omega
  have hq : q<12*b := by dsimp [q]; split <;> omega
  have ha : a<12*b := by dsimp [a]; split <;> omega
  have hset : (neighbors (oscMarker b hb) v).image Fin.val={p,q,a} := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
      have h := adj_oscMarker.mp (mem_neighbors.mp hw)
      simp only [mem_insert,mem_singleton]
      dsimp [p,q,a]
      split <;> split <;> split <;> omega
    · intro hx
      have hxx : x<12*b := by
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      let w : Vtx (24*b):=⟨x,by omega⟩
      refine mem_image.mpr ⟨w,mem_neighbors.mpr (adj_oscMarker.mpr ⟨hv,hxx,?_⟩),rfl⟩
      change v.val+1=x ∨ x+1=v.val ∨ (v.val=0 ∧ x+1=12*b) ∨
        (x=0 ∧ v.val+1=12*b) ∨ v.val+6*b=x ∨ x+6*b=v.val
      simp only [mem_insert,mem_singleton] at hx
      dsimp [p,q,a] at hx
      split at hx <;> split at hx <;> split at hx <;> omega
  have hpa : p≠a := by dsimp [p,a]; split <;> split <;> omega
  have hpq : p≠q := by dsimp [p,q]; split <;> split <;> omega
  have hqa : q≠a := by dsimp [q,a]; split <;> split <;> omega
  have hcount : ({p,q,a}:Finset ℕ).card=3 := by simp [hpa,hpq,hqa]
  unfold deg
  rw [←Finset.card_image_of_injective _ (fun _ _ h=>Fin.ext h),hset,hcount]

lemma oscMarker_deg_out {b : ℕ} (hb : 0<b) {v : Vtx (24*b)}
    (hv : 12*b≤v.val) : neighbors (oscMarker b hb) v=∅ := by
  ext w
  simp only [mem_neighbors,notMem_empty,iff_false]
  intro h
  have hh:=(adj_oscMarker.mp h).1
  omega

lemma oscMarker_supp {b : ℕ} (hb : 0<b) (v : Vtx (24*b)) :
    v∈osupp (oscMarker b hb) ↔ v.val<12*b := by
  rw [peak_supp_iff (oscMarker_valid hb)]
  constructor
  · rintro ⟨w,hw⟩
    exact (adj_oscMarker.mp hw).1
  · intro hv
    have h := oscMarker_regular hb hv
    have hp : 0<(neighbors (oscMarker b hb) v).card := by change 0<deg _ _; omega
    obtain ⟨w,hw⟩:=Finset.card_pos.mp hp
    exact ⟨w,mem_neighbors.mp hw⟩

lemma oscPath_supp {b : ℕ} (_hb : 0<b) (v : Vtx (24*b)) :
    v∈osupp (oscPath b) ↔ 12*b≤v.val := by
  rw [peak_supp_iff (oscPath_valid b)]
  constructor
  · rintro ⟨w,hw⟩
    exact (adj_oscPath.mp hw).1
  · intro hv
    by_cases h:v.val+1<24*b
    · let w:Vtx (24*b):=⟨v.val+1,h⟩
      exact ⟨w,adj_oscPath.mpr ⟨hv,by change 12*b≤v.val+1;omega,Or.inl rfl⟩⟩
    · let w:Vtx (24*b):=⟨v.val-1,by have:=v.isLt;omega⟩
      exact ⟨w,adj_oscPath.mpr ⟨hv,by change 12*b≤v.val-1;have:=v.isLt;omega,
        Or.inr (by change v.val-1+1=v.val;omega)⟩⟩

lemma oscPath_deg_le_two {b : ℕ} (v : Vtx (24*b)) : deg (oscPath b) v≤2 := by
  classical
  have hsub : (neighbors (oscPath b) v).image Fin.val ⊆ {v.val-1,v.val+1} := by
    intro x hx
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    have hh:=adj_oscPath.mp (mem_neighbors.mp hw)
    simp only [mem_insert,mem_singleton]
    omega
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h=>Fin.ext h)] at hh
  have hc : ({v.val-1,v.val+1}:Finset ℕ).card≤2 := by
    have hx:v.val-1≠v.val+1:=by omega
    simp [hx]
  exact hh.trans hc

lemma oscPath_deg_out {b : ℕ} {v : Vtx (24*b)} (hv : v.val<12*b) :
    neighbors (oscPath b) v=∅ := by
  ext w
  simp only [mem_neighbors,notMem_empty,iff_false]
  intro h
  have hh:=(adj_oscPath.mp h).1
  omega

lemma oscChord_adj_cases {b : ℕ} {s : Fin 3} {p : Fin b×Fin b}
    {v w : Vtx (24*b)} (he : edge v w=oscChord s p) :
    (v=(oscChord s p).1 ∧ w=(oscChord s p).2) ∨
    (v=(oscChord s p).2 ∧ w=(oscChord s p).1) := by
  have hh:=(oscChord_bounds s p).2.2
  have hle:(oscChord s p).1≤(oscChord s p).2:=by change (oscChord s p).1.val≤(oscChord s p).2.val;omega
  have he' : edge v w=edge (oscChord s p).1 (oscChord s p).2 := by
    rw [edge_of_le hle]
    exact he
  exact edge_eq_iff.mp he'

lemma oscChords_deg_le_one {b : ℕ} (I : Finset (Fin 3)) (c : OscChoice b)
    (v : Vtx (24*b)) : deg (oscChords I c) v≤1 := by
  classical
  unfold deg
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨s,hs,hse⟩:=mem_image.mp (mem_neighbors.mp hx).2
  obtain ⟨t,ht,hte⟩:=mem_image.mp (mem_neighbors.mp hy).2
  rcases oscChord_adj_cases hse.symm with ⟨hvs,hxs⟩|⟨hvs,hxs⟩ <;>
    rcases oscChord_adj_cases hte.symm with ⟨hvt,hyt⟩|⟨hvt,hyt⟩
  · have hst:=oscChord_left_slot (hvs.symm.trans hvt)
    subst t
    exact hxs.trans hyt.symm
  · exact False.elim (oscChord_cross_ne s t (c s) (c t) (hvs.symm.trans hvt))
  · exact False.elim (oscChord_cross_ne t s (c t) (c s) (hvt.symm.trans hvs))
  · have hst:=oscChord_right_slot (hvs.symm.trans hvt)
    subst t
    exact hxs.trans hyt.symm

lemma oscChords_deg_out {b : ℕ} (I : Finset (Fin 3)) (c : OscChoice b)
    {v : Vtx (24*b)} (hv : v.val≤12*b) : neighbors (oscChords I c) v=∅ := by
  ext w
  simp only [mem_neighbors,notMem_empty,iff_false]
  intro hw
  obtain ⟨s,_,he⟩:=mem_image.mp hw.2
  have h:=oscChord_bounds s (c s)
  rcases oscChord_adj_cases he.symm with ⟨hh,_⟩|⟨hh,_⟩
  · rw [hh] at hv
    omega
  · rw [hh] at hv
    omega

lemma oscPartial_degree {b : ℕ} (hb : 0<b) (I : Finset (Fin 3)) (c : OscChoice b) :
    DegThree (oscMarker b hb∪oscPath b∪oscChords I c) := by
  intro v
  unfold deg
  rw [peak_neighbors_union,peak_neighbors_union]
  by_cases hv:v.val<12*b
  · rw [oscPath_deg_out hv,oscChords_deg_out I c (by omega),union_empty,union_empty]
    exact (oscMarker_regular hb hv).le
  · rw [oscMarker_deg_out hb (by omega),empty_union]
    have hh := Finset.card_union_le (neighbors (oscPath b) v) (neighbors (oscChords I c) v)
    have hp:=oscPath_deg_le_two v
    have hc:=oscChords_deg_le_one I c v
    unfold deg at hp hc
    omega

lemma oscPartial_valid {b : ℕ} (hb : 0<b) (I : Finset (Fin 3)) (c : OscChoice b) :
    Valid (oscMarker b hb∪oscPath b∪oscChords I c) :=
  peak_valid_union (peak_valid_union (oscMarker_valid hb) (oscPath_valid b)) (oscChords_valid I c)

/-- All marker and all payload vertices occur, even with no optional chords. -/
lemma oscPartial_supp {b : ℕ} (hb : 0<b) (I : Finset (Fin 3)) (c : OscChoice b) :
    osupp (oscMarker b hb∪oscPath b∪oscChords I c)=univ := by
  apply eq_univ_of_forall
  intro v
  by_cases hv:v.val<12*b
  · exact osupp_mono (fun e he=>mem_union_left _ (mem_union_left _ he))
      ((oscMarker_supp hb v).mpr hv)
  · exact osupp_mono (fun e he=>mem_union_left _ (mem_union_right _ he))
      ((oscPath_supp hb v).mpr (by omega))

lemma oscMarker_supp_card {b : ℕ} (hb : 0<b) : (osupp (oscMarker b hb)).card=12*b := by
  classical
  let f : Fin (12*b)→Vtx (24*b):=fun i=>⟨i.val,by have:=i.isLt;omega⟩
  have hset:osupp (oscMarker b hb)=univ.image f := by
    ext v
    rw [oscMarker_supp hb]
    constructor
    · intro hv
      exact mem_image.mpr ⟨⟨v.val,hv⟩,mem_univ _,Fin.ext rfl⟩
    · intro hv
      obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      exact i.isLt
  have hfi : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hh:=congrArg (fun z:Vtx (24*b)=>z.val) he
    exact hh
  rw [hset,Finset.card_image_of_injective _ hfi]
  simp

lemma oscPayload_leaf {b : ℕ} (hb : 0<b) (I : Finset (Fin 3)) (c : OscChoice b)
    (v : Vtx (24*b)) (hv:v.val=12*b) :
    deg (oscMarker b hb∪oscPath b∪oscChords I c) v≤1 := by
  unfold deg
  rw [peak_neighbors_union,peak_neighbors_union,oscMarker_deg_out hb (by omega),
    empty_union,oscChords_deg_out I c (by omega),union_empty]
  have hsub : (neighbors (oscPath b) v).image Fin.val⊆{v.val+1} := by
    intro x hx
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    have h:=adj_oscPath.mp (mem_neighbors.mp hw)
    simp only [mem_singleton]
    omega
  have h:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h=>Fin.ext h),card_singleton] at h
  exact h

end SSGraphIntersections
