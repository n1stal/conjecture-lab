module
public import Model
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L)
variable {inf : Option L} {l m : L} {x y z : P}

@[simp] lemma visible_none : G.visible none = Finset.univ := rfl
@[simp] lemma mem_visible_some (i : L) (x : P) : x ∈ G.visible (some i) ↔ x ∉ G.pts i := by simp [visible]
@[simp] lemma slice_none (l : L) : G.slice none l = G.pts l := by simp [slice]
omit [Fintype L] [DecidableEq L] in
@[simp] lemma active_none (l : L) : active none l := by simp [active]
omit [Fintype L] [DecidableEq L] in
@[simp] lemma active_some (i l : L) : active (some i) l ↔ l ≠ i := by simp [active, ne_comm]
lemma slice_sub : G.slice inf l ⊆ G.visible inf := Finset.inter_subset_right
lemma slice_pts : G.slice inf l ⊆ G.pts l := Finset.inter_subset_left
lemma mem_slice : x ∈ G.slice inf l ↔ x ∈ G.pts l ∧ x ∈ G.visible inf := by simp [slice]
lemma inactive_no_mem (h : x ∈ G.slice inf l) : active inf l := by
  cases inf with
  | none => simp
  | some i =>
    intro hEq
    have he : i=l := Option.some.inj hEq
    subst i
    exact (G.mem_visible_some l x).mp (G.slice_sub h) (G.slice_pts h)
lemma unique_meet (hlm : l ≠ m) (hxl : x∈G.pts l) (hxm : x∈G.pts m)
    (hyl : y∈G.pts l) (hym : y∈G.pts m) : x=y := by
  by_contra h
  exact hlm (G.join_unique x y h l m hxl hyl hxm hym)
lemma meet_card (hlm : l ≠ m) : (G.pts l ∩ G.pts m).card = 1 := by
  obtain ⟨x,hxl,hxm⟩ := G.meet_exists l m hlm
  have he : G.pts l ∩ G.pts m = {x} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun ⟨hy1,hy2⟩ => G.unique_meet hlm hy1 hy2 hxl hxm, fun h => h ▸ ⟨hxl,hxm⟩⟩
  simp [he]

def width (inf : Option L) : ℕ := if inf.isSome then G.q else G.q+1
lemma slice_card (hl : active inf l) : (G.slice inf l).card = G.width inf := by
  cases inf with
  | none => simp [width, G.line_card]
  | some i =>
    have hne : l ≠ i := (active_some i l).mp hl
    have he : G.slice (some i) l = G.pts l \ G.pts i := by ext u; simp [slice,visible]
    rw [he]
    simp [width]
    have hh := Finset.card_sdiff_add_card_inter (G.pts l) (G.pts i)
    rw [G.meet_card hne, G.line_card] at hh
    omega
lemma visible_card : (G.visible inf).card = if inf.isSome then G.q^2 else G.q^2+G.q+1 := by
  cases inf with
  | none => simp [G.point_card]
  | some i =>
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (G.pts i))
    simp [G.line_card, G.point_card] at hh
    simpa [visible] using (show (Finset.univ \ G.pts i).card = G.q^2 by omega)
lemma width_ge (hv : G.valid inf) : 3 ≤ G.width inf := by
  rcases hv with h | h
  · subst inf; simp [width]; have hq := G.q_ge; omega
  · cases inf <;> simp [width] <;> omega
lemma outside_two_size (hv : G.valid inf) : 2 * G.width inf < (G.visible inf).card := by
  rw [G.visible_card]
  cases inf with
  | none =>
    simp [width]
    have hq := G.q_ge
    nlinarith
  | some i =>
    have hq : 3≤G.q := hv.resolve_left (by simp)
    simp [width]
    nlinarith
lemma join_slice (hx : x∈G.visible inf) (hy : y∈G.visible inf) (hxy : x≠y) :
    ∃ l : L, active inf l ∧ x∈G.slice inf l ∧ y∈G.slice inf l := by
  obtain ⟨l,hxl,hyl⟩ := G.join_exists x y hxy
  have hxs := (G.mem_slice (inf:=inf) (l:=l)).mpr ⟨hxl,hx⟩
  exact ⟨l,G.inactive_no_mem hxs,hxs,(G.mem_slice).mpr ⟨hyl,hy⟩⟩
lemma unique_slice (hxy : x≠y) (hxl:x∈G.slice inf l) (hyl:y∈G.slice inf l)
    (hxm:x∈G.slice inf m) (hym:y∈G.slice inf m) : l=m :=
  G.join_unique x y hxy l m (G.slice_pts hxl) (G.slice_pts hyl) (G.slice_pts hxm) (G.slice_pts hym)
lemma slice_pair (hv : G.valid inf) (hl : active inf l) :
    ∃ x y : P, x∈G.slice inf l ∧ y∈G.slice inf l ∧ x≠y := by
  apply Finset.one_lt_card_iff.mp
  rw [G.slice_card hl]
  have h := G.width_ge hv
  omega
lemma slice_pair_except (hv : G.valid inf) (hl : active inf l) (w : P) :
    ∃ x y : P, x∈G.slice inf l ∧ y∈G.slice inf l ∧ x≠y ∧ x≠w ∧ y≠w := by
  have hc : 1 < ((G.slice inf l).erase w).card := by
    have hh := Finset.pred_card_le_card_erase (s:=G.slice inf l) (a:=w)
    rw [G.slice_card hl] at hh
    have hw := G.width_ge hv
    omega
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hc
  exact ⟨x,y,(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hy).2,hxy,(Finset.mem_erase.mp hx).1,(Finset.mem_erase.mp hy).1⟩
lemma slice_diff_nonempty (hv : G.valid inf) (hl : active inf l) (hlm:l≠m) :
    ∃ x ∈ G.slice inf l, x∉G.slice inf m := by
  by_contra h
  push Not at h
  obtain ⟨x,y,hx,hy,hxy⟩ := G.slice_pair hv hl
  exact hlm (G.unique_slice hxy hx hy (h x hx) (h y hy))
lemma outside_two (hv:G.valid inf) (hl:active inf l) (hm:active inf m) :
    ∃ x∈G.visible inf, x∉G.slice inf l ∧ x∉G.slice inf m := by
  have hc := Finset.card_union_le (s:=G.slice inf l) (t:=G.slice inf m)
  rw [G.slice_card hl,G.slice_card hm] at hc
  have hv' := G.outside_two_size hv
  have hh : (G.slice inf l ∪ G.slice inf m).card < (G.visible inf).card := by omega
  obtain ⟨x,hx,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  simpa only [Finset.mem_union,not_or] using (show ∃ x∈G.visible inf, x∉(G.slice inf l ∪ G.slice inf m) from ⟨x,hx,hnot⟩)

lemma outside_pair_except (hv : G.valid inf) (hl : active inf l) (w:P) :
    ∃ x∈G.visible inf, x∉G.slice inf l ∧ x≠w := by
  have hc := Finset.card_sdiff_add_card_eq_card (G.slice_sub (l:=l) (inf:=inf))
  have hw := G.width_ge hv
  have hh := G.outside_two_size hv
  rw [G.slice_card hl] at hc
  have hp : 1 < (G.visible inf \ G.slice inf l).card := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hp
  by_cases hxw : x=w
  · exact ⟨y,(Finset.mem_sdiff.mp hy).1,(Finset.mem_sdiff.mp hy).2,fun he => hxy (hxw.trans he.symm)⟩
  · exact ⟨x,(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2,hxw⟩
end PlaneDeg.Plane
