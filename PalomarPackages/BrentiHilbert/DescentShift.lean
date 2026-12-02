module
public import Standardization

@[expose] public section
open Finset
namespace BrentiHilbert

def prefixDesc (μ : YoungDiagram) (T : Standard μ) (i : Fin μ.card) : ℕ :=
  (Finset.filter (fun k : Fin (μ.card-1) => k.val < i.val) (descentSet μ T)).card

theorem prefix_mono (μ : YoungDiagram) (T : Standard μ) :
    Monotone (prefixDesc μ T) := by
  intro i j hij
  unfold prefixDesc
  apply card_le_card
  intro k hk
  simp only [mem_filter] at hk ⊢
  exact ⟨hk.1,lt_of_lt_of_le hk.2 hij⟩

theorem prefix_le_desc (μ : YoungDiagram) (T : Standard μ) (i : Fin μ.card) :
    prefixDesc μ T i≤desc μ T := card_filter_le _ _

theorem prefix_start (μ : YoungDiagram) (T : Standard μ) (h : 0<μ.card) :
    prefixDesc μ T ⟨0,h⟩=0 := by simp [prefixDesc]

theorem prefix_end (μ : YoungDiagram) (T : Standard μ) (h : 0<μ.card) :
    prefixDesc μ T ⟨μ.card-1,by omega⟩=desc μ T := by
  unfold prefixDesc desc
  congr 1
  apply filter_eq_self.mpr
  intro k hk
  exact k.isLt

theorem desc_bound_total (μ : YoungDiagram) (T : Standard μ) :
    desc μ T≤μ.card-1 := by
  unfold desc descentSet
  simpa using card_filter_le (Finset.univ : Finset (Fin (μ.card-1))) (Descends μ T)

theorem prefix_succ (μ : YoungDiagram) (T : Standard μ) (k : Fin (μ.card-1)) :
    prefixDesc μ T (nextIdx μ k)=prefixDesc μ T (prevIdx μ k)+(if Descends μ T k then 1 else 0) := by
  unfold prefixDesc
  have hn : k∉(descentSet μ T).filter (fun j=>j.val<(prevIdx μ k).val) := by
    simp [prevIdx]
  by_cases hk:Descends μ T k
  · have he : (descentSet μ T).filter (fun j=>j.val<(nextIdx μ k).val)=
        insert k ((descentSet μ T).filter (fun j=>j.val<(prevIdx μ k).val)) := by
      ext j
      simp only [mem_insert,prevIdx,nextIdx]
      by_cases hj:j=k
      · subst j
        simp [descentSet,hk]
      · have hne:j.val≠k.val:=fun h=>hj (Fin.ext h)
        simp only [hj,false_or]
        by_cases hm:j∈descentSet μ T <;> simp [hm]; omega
    rw [he,card_insert_of_notMem hn,ite_eq_left hk]
  · have he : (descentSet μ T).filter (fun j=>j.val<(nextIdx μ k).val)=
        (descentSet μ T).filter (fun j=>j.val<(prevIdx μ k).val) := by
      ext j
      simp only [prevIdx,nextIdx]
      by_cases hj:j=k
      · subst j
        simp [descentSet,hk]
      · have hne:j.val≠k.val:=fun h=>hj (Fin.ext h)
        by_cases hm:j∈descentSet μ T <;> simp [hm]; omega
    rw [he,ite_eq_right hk,add_zero]

theorem mono_from_adj (μ : YoungDiagram) (f : Fin μ.card→ℕ)
    (h : ∀ k,f (prevIdx μ k)≤f (nextIdx μ k)) : Monotone f := by
  intro i j hij
  have aux : ∀ n:ℕ, ∀ hn:n<μ.card,i.val≤n→f i≤f ⟨n,hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hi
      by_cases he:n=i.val
      · have heq:(⟨n,hn⟩:Fin μ.card)=i:=Fin.ext he
        rw [heq]
      · let k:Fin (μ.card-1):=⟨n-1,by omega⟩
        have hp : prevIdx μ k=⟨n-1,by omega⟩ := rfl
        have hq : nextIdx μ k=⟨n,hn⟩ := by
          apply Fin.ext
          change n-1+1=n
          omega
        have hh:=h k
        rw [hp,hq] at hh
        exact (ih (n-1) (by omega) (by omega) (by omega)).trans hh
  exact aux j.val j.isLt hij

theorem label_shift_mono {μ : YoungDiagram} {T : Standard μ} {q : ℕ}
    (g : Labels μ T q) :
    Monotone (fun i => (g.val i).val-prefixDesc μ T i) := by
  apply mono_from_adj
  intro k
  have hp := prefix_succ μ T k
  have h1 : prevIdx μ k≤nextIdx μ k := by simp [prevIdx,nextIdx]
  have hg : (g.val (prevIdx μ k)).val≤(g.val (nextIdx μ k)).val := g.property.1 h1
  by_cases hk:Descends μ T k
  · rw [ite_eq_left hk] at hp
    have hs : (g.val (prevIdx μ k)).val<(g.val (nextIdx μ k)).val := g.property.2 k hk
    omega
  · rw [ite_eq_right hk] at hp
    omega

theorem prefix_le_label {μ : YoungDiagram} {T : Standard μ} {q : ℕ}
    (g : Labels μ T q) (i : Fin μ.card) :
    prefixDesc μ T i≤(g.val i).val := by
  have aux : ∀ n:ℕ,∀ hn:n<μ.card,prefixDesc μ T ⟨n,hn⟩≤(g.val ⟨n,hn⟩).val := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hn0:n=0
      · subst n
        rw [prefix_start μ T hn]
        omega
      · let k:Fin (μ.card-1):=⟨n-1,by omega⟩
        have hp : prevIdx μ k=⟨n-1,by omega⟩ := rfl
        have hq : nextIdx μ k=⟨n,hn⟩ := by
          apply Fin.ext
          change n-1+1=n
          omega
        have hh:=ih (n-1) (by omega) (by omega)
        rw [←hp] at hh
        have hs:=prefix_succ μ T k
        have hprev : prevIdx μ k≤nextIdx μ k := by simp [prevIdx,nextIdx]
        have hg : (g.val (prevIdx μ k)).val≤(g.val (nextIdx μ k)).val := g.property.1 hprev
        have hnext : prefixDesc μ T (nextIdx μ k)≤(g.val (nextIdx μ k)).val := by
          by_cases hk:Descends μ T k
          · rw [ite_eq_left hk] at hs
            have ht : (g.val (prevIdx μ k)).val<(g.val (nextIdx μ k)).val := g.property.2 k hk
            omega
          · rw [ite_eq_right hk] at hs
            omega
        rwa [hq] at hnext
  exact aux i.val i.isLt

abbrev WeakLabels (d q : ℕ) := {f:Fin d→Fin q // Monotone f}

noncomputable instance (d q : ℕ) : Fintype (WeakLabels d q) := Fintype.ofFinite _

noncomputable def shiftLabelsEquiv (μ : YoungDiagram) (T : Standard μ) (q : ℕ)
    (h : desc μ T<q) : Labels μ T q ≃ WeakLabels μ.card (q-desc μ T) where
  toFun g := by
    let f : Fin μ.card→ℕ := fun i=>(g.val i).val-prefixDesc μ T i
    have hmono : Monotone f:=label_shift_mono g
    have hb : ∀ i, f i<q-desc μ T := by
      intro i
      have hn:0<μ.card := by have := i.isLt; omega
      let last : Fin μ.card:=⟨μ.card-1,by omega⟩
      have hi:i≤last := by change i.val≤μ.card-1; have := i.isLt; omega
      have hlast:=hmono hi
      have hpd : prefixDesc μ T last=desc μ T := prefix_end μ T hn
      have hlq := (g.val last).isLt
      dsimp [f] at hlast ⊢
      rw [hpd] at hlast
      omega
    exact ⟨fun i=>⟨f i,hb i⟩,by intro i j hij;exact hmono hij⟩
  invFun f := by
    let g : Fin μ.card→Fin q:=fun i=>⟨(f.val i).val+prefixDesc μ T i,by
      have h1: (f.val i).val<q-desc μ T:=(f.val i).isLt
      have h2:=prefix_le_desc μ T i
      omega⟩
    refine ⟨g,?_,?_⟩
    · intro i j hij
      have h1: (f.val i).val≤(f.val j).val:=f.property hij
      have h2:=prefix_mono μ T hij
      change (f.val i).val+prefixDesc μ T i≤(f.val j).val+prefixDesc μ T j
      omega
    · intro k hk
      have hp:=prefix_succ μ T k
      rw [ite_eq_left hk] at hp
      have h1:prevIdx μ k≤nextIdx μ k:=by simp [prevIdx,nextIdx]
      have h2:(f.val (prevIdx μ k)).val≤(f.val (nextIdx μ k)).val:=f.property h1
      change (f.val (prevIdx μ k)).val+prefixDesc μ T (prevIdx μ k)<
        (f.val (nextIdx μ k)).val+prefixDesc μ T (nextIdx μ k)
      omega
  left_inv g := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (g.val i).val-prefixDesc μ T i+prefixDesc μ T i=(g.val i).val
    exact Nat.sub_add_cancel (prefix_le_label g i)
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (f.val i).val+prefixDesc μ T i-prefixDesc μ T i=(f.val i).val
    omega

#print axioms shiftLabelsEquiv
end BrentiHilbert
