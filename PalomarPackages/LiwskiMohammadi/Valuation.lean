module
public import Certificate
@[expose] public section
namespace LM
lemma r_seq : ∀ s : List F, Proper s →
  r (s.foldr (fun (a b : F) => a ∪ b) (∅ : F)) ≤ ((s.foldr (fun (a b : F) => a ∪ b) (∅ : F)).card : ℤ) - s.length
  | [], _ => by decide
  | C::s, hs => by
    have h := r_seq s hs.2.1
    have hc := r_add_circuit C (s.foldr (fun (a b : F) => a ∪ b) (∅ : F)) hs.1 hs.2.2
    have hm := Finset.card_sdiff_add_card_inter C (s.foldr (fun (a b : F) => a ∪ b) (∅ : F))
    have hu := Finset.card_union_add_card_inter C (s.foldr (fun (a b : F) => a ∪ b) (∅ : F))
    simp only [List.foldr_cons, List.length_cons]
    omega

lemma g_seq (D : F) (s : List F) (hs : Proper s) : g D ≤ seqVal D s := by
  cases s with
  | nil => simpa [seqVal] using g_card D
  | cons C s =>
    have h := r_seq (C::s) hs
    let E := (C::s).foldr (fun (a b : F) => a ∪ b) (∅ : F)
    have hc : C ⊆ E := Finset.subset_union_left
    have hg := g_mono D (D ∪ E) Finset.subset_union_left
    rw [g_eq_r_union_of_circ C (D∪E) hs.1 (hc.trans Finset.subset_union_right)] at hg
    have hL := r_lip_union D E
    have hm := Finset.card_sdiff_add_card_inter D E
    have hu := Finset.card_union_add_card_inter D E
    change r E ≤ (E.card : ℤ) - (C::s).length at h
    change g D ≤ ((D ∪ E).card : ℤ) - (C::s).length
    omega

lemma initial_g : Initial g := by
  intro D
  refine ⟨fun s hs => g_seq D s hs, ?_⟩
  obtain ⟨s,_,hs,he⟩ := g_witness D
  exact ⟨s,hs,he⟩

lemma initial_eq {v : Val} (hv : Initial v) : v = g := by
  funext D
  obtain ⟨s,hs,he⟩ := (hv D).2
  obtain ⟨t,ht,ht'⟩ := (initial_g D).2
  have hvg := (hv D).1 t ht
  have hgv := (initial_g D).1 s hs
  omega

lemma terminal_g : Terminal g := by
  rintro ⟨w,h⟩
  rcases h with h | h | h
  · obtain ⟨C,D,E,he,hi,hlt,_⟩ := h
    exact (not_lt_of_ge (g_comb C D E he hi)) hlt
  · obtain ⟨C,D,hi,hlt,_⟩ := h.2
    exact (not_lt_of_ge (g_mono C D hi.le)) hlt
  · obtain ⟨C,D,hi,hlt,_⟩ := h.2.2
    exact (not_lt_of_ge (g_lip C D hi.le)) hlt

lemma g_not_submod : ¬ Submod g := by
  intro hm
  have h := hm A B
  have hc : ¬ g (A∪B)+g (A∩B) ≤ g A + g B := by decide
  exact hc h

lemma reached_g {v : Val} (h : Relation.ReflTransGen Step g v) : v = g := by
  induction h with
  | refl => rfl
  | tail h hs ih =>
    subst_vars
    exact False.elim (terminal_g ⟨_,hs⟩)

lemma refined_g : Refined g := ⟨g,initial_g,Relation.ReflTransGen.refl,terminal_g⟩
lemma refined_eq {v : Val} (h : Refined v) : v = g := by
  obtain ⟨u,hi,hr,_⟩ := h
  rw [initial_eq hi] at hr
  exact reached_g hr
end LM
