module
public import ESWeakP7SparseBase

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- Trim high degree vertices, preserving at least half the actual
induced ground under the stated exact degree budget. -/
lemma degree_prune {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hU:Uniform 2 G) (S:Finset α) (D:ℕ) (hD:0<D)
    (hs:4*edgeCount G S≤D*S.card):
    ∃ T⊆S,S.card≤2*T.card ∧ ∀v∈T,(neighbors G T v).card≤D := by
  classical
  let Bad:=S.filter (fun v=>D<(neighbors G S v).card)
  let T:=S\Bad
  have hBad:Bad⊆S:=filter_subset _ _
  have hT:T⊆S:=sdiff_subset
  have hB:D*Bad.card≤2*edgeCount G S:=by
    calc
      _=∑v∈Bad,D:=by simp [Nat.mul_comm]
      _≤∑v∈Bad,(neighbors G S v).card:=sum_le_sum fun v hv=>(mem_filter.mp hv).2.le
      _≤∑v∈S,(neighbors G S v).card:=sum_le_sum_of_subset_of_nonneg hBad (fun _ _ _=>Nat.zero_le _)
      _=_:=neighbor_sum hU S
  have hcard:T.card+Bad.card=S.card:=by
    rw [show T=S\Bad by rfl,card_sdiff_of_subset hBad]
    exact Nat.sub_add_cancel (card_le_card hBad)
  have hbad:2*Bad.card≤S.card:=by
    apply Nat.le_of_mul_le_mul_left (c:=D) _ hD
    nlinarith only [hB,hs]
  refine ⟨T,hT,by omega,?_⟩
  intro v hv
  have hn:v∉Bad:=(mem_sdiff.mp hv).2
  have hdeg:(neighbors G S v).card≤D:=by
    by_contra! hb
    exact hn (mem_filter.mpr ⟨hT hv,hb⟩)
  exact (card_le_card (neighbors_mono G hT v)).trans hdeg

/-- Standard maximum-degree independent-set argument, with all
actual edges and vertices retained in the statement. -/
lemma greedy_maxdeg {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hU:Uniform 2 G) (S:Finset α) (D:ℕ)
    (hdeg:∀v∈S,(neighbors G S v).card≤D):
    ∃ I⊆S,Independent G I∧S.card≤(D+1)*I.card := by
  classical
  have main:∀ n:ℕ,∀ T:Finset α,T.card=n→
      (∀v∈T,(neighbors G T v).card≤D)→
      ∃ I⊆T,Independent G I∧T.card≤(D+1)*I.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard ht
      by_cases he:T=∅
      · subst T
        refine ⟨∅,empty_subset _,?_,by simp⟩
        intro E hE hsub
        have h:=card_le_card hsub
        rw [hU E hE,card_empty] at h
        omega
      · obtain ⟨v,hv⟩:=nonempty_iff_ne_empty.mpr he
        let W:=insert v (neighbors G T v)
        let R:=T\W
        have hWT:W⊆T:=insert_subset hv (neighbors_subset G T v)
        have hR:R⊆T:=sdiff_subset
        have hWne:W.Nonempty:=⟨v,mem_insert_self _ _⟩
        have hWc:W.card≤D+1:=by
          have hdegV:=ht v hv
          exact (card_insert_le _ _).trans (by omega)
        have hsplit:R.card+W.card=T.card:=by
          rw [show R=T\W by rfl,card_sdiff_of_subset hWT]
          exact Nat.sub_add_cancel (card_le_card hWT)
        have hrn:R.card<n:=by
          have hpos:=card_pos.mpr hWne
          omega
        obtain ⟨I,hI,hInd,hIc⟩:=ih R.card hrn R rfl
          (fun u hu=>(card_le_card (neighbors_mono G hR u)).trans (ht u (hR hu)))
        have hvI:v∉I:=fun h=>(mem_sdiff.mp (hI h)).2 (mem_insert_self _ _)
        refine ⟨insert v I,insert_subset hv (hI.trans hR),?_,?_⟩
        · apply (independent_pairs hU).mpr
          intro a ha b hb hab hE
          rcases mem_insert.mp ha with rfl|ha'
          · have hb':b∈I:=by
              rcases mem_insert.mp hb with he|he
              · exact (hab he.symm).elim
              · exact he
            have hbR:=hI hb'
            have hbN:b∈neighbors G T a:=neighbors_mem.mpr ⟨hR hbR,hab.symm,by simpa [pair_comm] using hE⟩
            exact (mem_sdiff.mp hbR).2 (mem_insert_of_mem hbN)
          · rcases mem_insert.mp hb with rfl|hb'
            · have haR:=hI ha'
              have haN:a∈neighbors G T b:=neighbors_mem.mpr ⟨hR haR,hab,hE⟩
              exact (mem_sdiff.mp haR).2 (mem_insert_of_mem haN)
            · exact (independent_pairs hU).mp hInd a ha' b hb' hab hE
        · rw [card_insert_of_notMem hvI]
          nlinarith [hsplit,hIc,hWc]
  exact main S.card S rfl hdeg

end ErdosSos1986.P7
