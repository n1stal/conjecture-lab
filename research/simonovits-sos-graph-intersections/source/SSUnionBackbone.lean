module
public import SSGraphBase
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

/-- At scale q the template has s=q+2 optional edges, 4q+6 saturated
triangles in a path, and 2q+4 port vertices. -/
abbrev Size (q : ℕ) := 4*q+6
abbrev Core (q : ℕ) := Fin ((4*q+6)) × Fin 3
abbrev Port (q : ℕ) := Fin (2*q+4)
abbrev Slot (q : ℕ) := Fin (q+2)
abbrev Node (q : ℕ) := Core q ⊕ Port q

/-- Two attachments of each port. Port zero joins the two spare end
vertices. Port one joins triangles 0 and 1, port two joins the last
triangle and triangle 2, and all the other attachments use consecutive
pairs of remaining triangle indices. -/
def leftCore {q : ℕ} (p : Port q) : Core q :=
  if p.val=0 then (⟨0,by omega⟩,1)
  else if p.val=1 then (⟨0,by omega⟩,2)
  else if p.val=2 then (⟨(4*q+6)-1,by omega⟩,2)
  else (⟨2*p.val-3,by have:=p.isLt;omega⟩,2)

def rightCore {q : ℕ} (p : Port q) : Core q :=
  if p.val=0 then (⟨(4*q+6)-1,by omega⟩,0)
  else if p.val=1 then (⟨1,by omega⟩,2)
  else if p.val=2 then (⟨2,by omega⟩,2)
  else (⟨2*p.val-2,by have:=p.isLt;omega⟩,2)

/-- External neighbor of a saturated core vertex. This is independent
of the optional port-port edges. -/
def external {q : ℕ} (c : Core q) : Node q :=
  if c.2.val=0 then
    if h : c.1.val+1<(4*q+6) then Sum.inl (⟨c.1.val+1,h⟩,1)
    else Sum.inr ⟨0,by omega⟩
  else if c.2.val=1 then
    if h : 0<c.1.val then Sum.inl (⟨c.1.val-1,by have:=c.1.isLt;omega⟩,0)
    else Sum.inr ⟨0,by omega⟩
  else if c.1.val≤1 then Sum.inr ⟨1,by omega⟩
  else if h : c.1.val=2 ∨ c.1.val=(4*q+6)-1 then Sum.inr ⟨2,by omega⟩
  else Sum.inr ⟨(c.1.val+3)/2,by have:=c.1.isLt;omega⟩

lemma external_core {q : ℕ} {c d : Core q} :
    external c=Sum.inl d ↔
      (c.2.val=0 ∧ d.2.val=1 ∧ c.1.val+1=d.1.val) ∨
      (c.2.val=1 ∧ d.2.val=0 ∧ d.1.val+1=c.1.val) := by
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  have hi:=i.isLt
  have hj:=j.isLt
  have hk:=k.isLt
  have hl:=l.isLt
  unfold external
  dsimp only
  split_ifs
  all_goals try (simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq,Fin.ext_iff,Fin.val_mk,Fin.val_ofNat,Fin.val_zero,Fin.val_one,Fin.val_two,Prod.fst,Prod.snd])
  all_goals try norm_num
  all_goals omega

lemma external_port {q : ℕ} {c : Core q} {p : Port q} :
    external c=Sum.inr p ↔ c=leftCore p ∨ c=rightCore p := by
  rcases c with ⟨i,j⟩
  have hi:=i.isLt
  have hj:=j.isLt
  have hp:=p.isLt
  unfold external leftCore rightCore
  dsimp only
  split_ifs
  all_goals try (simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq,Fin.ext_iff,Fin.val_mk,Fin.val_ofNat,Fin.val_zero,Fin.val_one,Fin.val_two,Prod.fst,Prod.snd])
  all_goals try norm_num
  all_goals try (simp only [Fin.ext_iff,Fin.val_zero,Fin.val_one,Fin.val_two])
  all_goals omega

lemma external_distinct_clique {q : ℕ} {c d : Core q} (h : external c=Sum.inl d) : c.1≠d.1 := by
  intro he
  have hv:=congrArg Fin.val he
  rw [external_core] at h
  omega

lemma left_index_val {q : ℕ} (p : Port q) : (leftCore p).1.val =
    (if p.val=0 then 0 else if p.val=1 then 0 else if p.val=2 then 4*q+5 else 2*p.val-3) := by
  unfold leftCore
  split_ifs <;> dsimp <;> omega

lemma right_index_val {q : ℕ} (p : Port q) : (rightCore p).1.val =
    (if p.val=0 then 4*q+5 else if p.val=1 then 1 else if p.val=2 then 2 else 2*p.val-2) := by
  unfold rightCore
  split_ifs
  · change (4*q+6)-1=4*q+5
    omega
  · rfl
  · rfl
  · rfl

lemma left_right_index_ne {q : ℕ} (p : Port q) : (leftCore p).1≠(rightCore p).1 := by
  intro h
  have hv:=congrArg Fin.val h
  change (leftCore p).1.val=(rightCore p).1.val at hv
  rw [left_index_val,right_index_val] at hv
  have hp:=p.isLt
  split_ifs at hv <;> omega

/-- Optional matching pairs consecutive port labels 2i and 2i+1. -/
def slotOf {q : ℕ} (p : Port q) : Slot q := ⟨p.val/2,by have:=p.isLt;omega⟩
def mate {q : ℕ} (p : Port q) : Port q :=
  ⟨if p.val%2=0 then p.val+1 else p.val-1,by have:=p.isLt;split_ifs <;> omega⟩

def NativeRel {q : ℕ} (T : Finset (Slot q)) : Node q → Node q → Prop
  | Sum.inl c,Sum.inl d => (c.1=d.1 ∧ c.2≠d.2) ∨ external c=Sum.inl d
  | Sum.inl c,Sum.inr p => external c=Sum.inr p
  | Sum.inr p,Sum.inl c => external c=Sum.inr p
  | Sum.inr p,Sum.inr r => p≠r ∧ slotOf p=slotOf r ∧ slotOf p∈T

lemma nativeRel_symm {q : ℕ} {T : Finset (Slot q)} {a b : Node q} (h : NativeRel T a b) :
    NativeRel T b a := by
  cases a <;> cases b
  · simp only [NativeRel,external_core] at h ⊢
    rcases h with h|h|h
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr (Or.inr ⟨h.2.1,h.1,h.2.2⟩)
    · exact Or.inr (Or.inl ⟨h.2.1,h.1,h.2.2⟩)
  · exact h
  · exact h
  · exact ⟨h.1.symm,h.2.1.symm,h.2.1▸h.2.2⟩

lemma nativeRel_irrefl {q : ℕ} (T : Finset (Slot q)) (a : Node q) : ¬ NativeRel T a a := by
  cases a with
  | inl c => simp only [NativeRel,external_core];omega
  | inr p => simp [NativeRel]

lemma nativeRel_mono {q : ℕ} {T U : Finset (Slot q)} (hTU : T⊆U)
    {a b : Node q} (h : NativeRel T a b) : NativeRel U a b := by
  cases a <;> cases b
  · exact h
  · exact h
  · exact h
  · exact ⟨h.1,h.2.1,hTU h.2.2⟩

/-- Exact core neighbor list, consisting of its two clique partners and
one external vertex. -/
noncomputable def coreNbors {q : ℕ} (c : Core q) : Finset (Node q) :=
  insert (external c) ((univ.erase c.2).image (fun j : Fin 3=>Sum.inl (c.1,j)))

lemma coreNbors_card {q : ℕ} (c : Core q) : (coreNbors c).card=3 := by
  classical
  unfold coreNbors
  have hnot : external c∉ (univ.erase c.2).image (fun j : Fin 3=>Sum.inl (c.1,j)) := by
    intro hm
    obtain ⟨j,hj,he⟩:=mem_image.mp hm
    exact external_distinct_clique he.symm rfl
  rw [card_insert_of_notMem hnot,card_image_of_injective]
  · simp
  · intro a b he
    exact congrArg Prod.snd (Sum.inl.inj he)

lemma mem_coreNbors {q : ℕ} {T : Finset (Slot q)} {c : Core q} {w : Node q} :
    w∈coreNbors c ↔ NativeRel T (Sum.inl c) w := by
  classical
  constructor
  · intro hw
    rcases mem_insert.mp hw with he|he
    · subst w
      cases h : external c with
      | inl d => exact Or.inr h
      | inr p => exact h
    · obtain ⟨j,hj,rfl⟩:=mem_image.mp he
      exact Or.inl ⟨rfl,(mem_erase.mp hj).1.symm⟩
  · intro hw
    cases w with
    | inl d =>
      rcases hw with ⟨hi,hj⟩|he
      · apply mem_insert.mpr
        right
        refine mem_image.mpr ⟨d.2,mem_erase.mpr ⟨hj.symm,mem_univ _⟩,?_⟩
        exact congrArg Sum.inl (Prod.ext hi rfl)
      · exact mem_insert.mpr (Or.inl he.symm)
    | inr p => exact mem_insert.mpr (Or.inl hw.symm)

lemma eq_mate_of_slot {q : ℕ} {p r : Port q} (hp : p≠r) (h : slotOf p=slotOf r) : r=mate p := by
  apply Fin.ext
  have hv:=congrArg Fin.val h
  have hne : p.val≠r.val := fun he=>hp (Fin.ext he)
  have hp':=p.isLt
  have hr':=r.isLt
  dsimp [slotOf] at hv
  dsimp [mate]
  split_ifs <;> omega

lemma native_port_neighbor_subset {q : ℕ} {T : Finset (Slot q)} {p : Port q} {w : Node q}
    (h : NativeRel T (Sum.inr p) w) :
    w∈({Sum.inl (leftCore p),Sum.inl (rightCore p),Sum.inr (mate p)} : Finset (Node q)) := by
  classical
  cases w with
  | inl c =>
    have hh:=external_port.mp h
    rcases hh with rfl|rfl <;> simp
  | inr r =>
    have hh:=eq_mate_of_slot h.1 h.2.1
    simp [hh]

lemma native_degree_bound {q : ℕ} (T : Finset (Slot q)) (a : Node q) :
    (univ.filter (NativeRel T a)).card≤3 := by
  classical
  cases a with
  | inl c =>
    have he : univ.filter (NativeRel T (Sum.inl c))=coreNbors c := by
      ext w
      simp only [mem_filter,mem_univ,true_and]
      exact (mem_coreNbors (T:=T)).symm
    rw [he,coreNbors_card]
  | inr p =>
    have hsub : univ.filter (NativeRel T (Sum.inr p)) ⊆
      ({Sum.inl (leftCore p),Sum.inl (rightCore p),Sum.inr (mate p)} : Finset (Node q)) := by
      intro w hw
      exact native_port_neighbor_subset (mem_filter.mp hw).2
    have hne : leftCore p≠rightCore p := fun he=>left_right_index_ne p (congrArg Prod.fst he)
    exact (card_le_card hsub).trans (by simp [hne])

lemma native_rel_core_edge {q : ℕ} {T : Finset (Slot q)} {c d : Core q}
    (h:c.1≠d.1) (hrel:NativeRel T (Sum.inl c) (Sum.inl d)) :
    c.1.val+1=d.1.val ∨ d.1.val+1=c.1.val := by
  rcases hrel with ⟨he,_⟩|he
  · exact (h he).elim
  · rw [external_core] at he
    exact he.elim (fun hh=>Or.inl hh.2.2) (fun hh=>Or.inr hh.2.2)

lemma native_rel_between_cliques {q : ℕ} (T : Finset (Slot q)) (i : Fin ((4*q+6))) (hi:i.val+1<(4*q+6)) :
    NativeRel T (Sum.inl (i,0)) (Sum.inl (⟨i.val+1,hi⟩,1)) :=
  Or.inr (external_core.mpr (Or.inl ⟨rfl,rfl,rfl⟩))

/-- One triangle cannot cross native core cliques. -/
lemma native_core_triangle {q : ℕ} {T : Finset (Slot q)} {a b c : Core q}
    (hab : NativeRel T (Sum.inl a) (Sum.inl b))
    (hbc : NativeRel T (Sum.inl b) (Sum.inl c))
    (hca : NativeRel T (Sum.inl c) (Sum.inl a)) : a.1=b.1 ∧ b.1=c.1 := by
  have habne : a≠b := by intro he;subst b;exact nativeRel_irrefl T _ hab
  have hbcne : b≠c := by intro he;subst c;exact nativeRel_irrefl T _ hbc
  have hcane : c≠a := by intro he;subst a;exact nativeRel_irrefl T _ hca
  have key : ∀ {u v w : Core q},v≠w→
      NativeRel T (Sum.inl u) (Sum.inl v)→NativeRel T (Sum.inl u) (Sum.inl w)→
      u.1≠v.1→u.1=w.1 := by
    intro u v w hne hv hw huv
    rcases hv with h|h
    · exact (huv h.1).elim
    rcases hw with h'|h'
    · exact h'.1
    · exact (hne (Sum.inl.inj (h.symm.trans h'))).elim
  by_cases h:a.1=b.1
  · refine ⟨h,?_⟩
    by_contra h'
    have he := key habne.symm (nativeRel_symm hbc) hca (Ne.symm h')
    exact h' (h.symm.trans he.symm)
  · have he:=key hbcne hab (nativeRel_symm hca) h
    have h' : b.1≠c.1 := fun hh=>h (he.trans hh.symm)
    have ha:=key hcane.symm (nativeRel_symm hab) hbc (Ne.symm h)
    exact (h' ha).elim

/-- The native port index is determined by its two attached clique
indices, even disregarding their order. -/
lemma port_index_injective {q : ℕ} {p r : Port q}
    (h : ((leftCore p).1=(leftCore r).1 ∧ (rightCore p).1=(rightCore r).1) ∨
         ((leftCore p).1=(rightCore r).1 ∧ (rightCore p).1=(leftCore r).1)) : p=r := by
  have hp:=p.isLt
  have hr:=r.isLt
  apply Fin.ext
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have h1':=(congrArg Fin.val h1)
    have h2':=(congrArg Fin.val h2)
    change (leftCore p).1.val=(leftCore r).1.val at h1'
    change (rightCore p).1.val=(rightCore r).1.val at h2'
    rw [left_index_val,left_index_val] at h1'
    rw [right_index_val,right_index_val] at h2'
    split_ifs at h1' h2' <;> omega
  · have h1':=(congrArg Fin.val h1)
    have h2':=(congrArg Fin.val h2)
    change (leftCore p).1.val=(rightCore r).1.val at h1'
    change (rightCore p).1.val=(leftCore r).1.val at h2'
    rw [left_index_val,right_index_val] at h1'
    rw [right_index_val,left_index_val] at h2'
    split_ifs at h1' h2' <;> omega

lemma no_reversed_end_port {q : ℕ} (p : Port q) :
    ¬ (((leftCore p).1.val=(4*q+6)-1 ∧ (rightCore p).1.val=(4*q+6)-2) ∨
       ((rightCore p).1.val=(4*q+6)-1 ∧ (leftCore p).1.val=(4*q+6)-2)) := by
  have hp:=p.isLt
  rw [left_index_val,right_index_val]
  split_ifs <;> omega

lemma native_node_card (q : ℕ) : Fintype.card (Node q)=14*q+22 := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

end UnionCounterexample
end SSGraphIntersections
