module
public import GenusModel
@[expose] public section
namespace GenusTutteStep
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y:Type*} [DecidableEq X] [DecidableEq Y]

def agrees (J:Finset X)(v z:X→Y):Prop := ∀x∈J,z x=v x

def allMarginalsZero (d:ℕ)(S:Finset (X→Y))(w:(X→Y)→ℤ):Prop :=
  ∀ (J:Finset X), J.card≤d→∀v:X→Y, ∑ z∈S.filter (agrees J v),w z=0

theorem support_card_two (S:Finset (X→Y))(w:(X→Y)→ℤ)(hS:S.Nonempty)
    (hnz:∀z∈S,w z≠0)(hz:∑z∈S,w z=0):2≤S.card:=by
  by_contra! h
  have hc:S.card=1:=by have :=card_pos.mpr hS; omega
  obtain ⟨z,hz'⟩:=card_eq_one.mp hc
  have hm:z∈S:=by simp [hz']
  rw [hz',sum_singleton] at hz
  exact hnz z hm hz

theorem support_total_zero {d:ℕ}{S:Finset (X→Y)}{w:(X→Y)→ℤ}
    (h:allMarginalsZero d S w)(v:X→Y):∑z∈S,w z=0:=by
  have h' :=h ∅ (by simp) v
  have he : S.filter (agrees ∅ v)=S := by ext z; simp [agrees]
  rw [he] at h'
  exact h'

theorem fiber_marginal_zero {d:ℕ}{S:Finset (X→Y)}{w:(X→Y)→ℤ}
    (h:allMarginalsZero (d+1) S w)(x:X)(y:Y):
    allMarginalsZero d (S.filter (fun z=>z x=y)) w := by
  intro J hJ v
  by_cases hx:x∈J
  · by_cases hy:v x=y
    · have he:(S.filter (fun z=>z x=y)).filter (agrees J v)=S.filter (agrees J v):=by
        ext z
        simp only [mem_filter]
        constructor
        · tauto
        · rintro ⟨hz,ha⟩
          exact ⟨⟨hz,(ha x hx).trans hy⟩,ha⟩
      rw [he]
      exact h J (by omega) v
    · have he:(S.filter (fun z=>z x=y)).filter (agrees J v)=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨⟨_,hzx⟩,ha⟩:=mem_filter.mp hz |>.imp_left mem_filter.mp
        exact hy ((ha x hx).symm.trans hzx)
      rw [he]
      simp
  · let v':X→Y:=Function.update v x y
    have he:(S.filter (fun z=>z x=y)).filter (agrees J v)=S.filter (agrees (insert x J) v'):=by
      ext z
      rw [mem_filter,mem_filter,mem_filter]
      constructor
      · rintro ⟨⟨hz,hzx⟩,ha⟩
        refine ⟨hz,?_⟩
        intro t ht
        rcases mem_insert.mp ht with rfl|ht
        · simpa [v'] using hzx
        · have htx:t≠x:=fun hh=>hx (hh ▸ ht)
          simpa [v',Function.update_of_ne htx] using ha t ht
      · rintro ⟨hz,ha⟩
        refine ⟨⟨hz,?_⟩,?_⟩
        · simpa [v'] using ha x (mem_insert_self _ _)
        · intro t ht
          have ht':t≠x:=fun hh=>hx (hh ▸ ht)
          simpa [v',Function.update_of_ne ht'] using ha t (mem_insert_of_mem ht)
    rw [he]
    exact h (insert x J) (by rw [card_insert_of_notMem hx]; omega) v'

theorem nonzero_marginal_support (d:ℕ)(S:Finset (X→Y))(w:(X→Y)→ℤ)
    (hS:S.Nonempty)(hnz:∀z∈S,w z≠0)(h:allMarginalsZero d S w) :
    2^(d+1)≤S.card := by
  induction d generalizing S with
  | zero =>
    obtain ⟨v,hv⟩:=hS
    have hh:=support_card_two S w ⟨v,hv⟩ hnz (support_total_zero h v)
    simpa using hh
  | succ d ih =>
    obtain ⟨v,hv⟩:=hS
    have hc:=support_card_two S w ⟨v,hv⟩ hnz (support_total_zero h v)
    obtain ⟨z,hz,hne⟩:=exists_mem_ne (s:=S) (by omega : 1<S.card) v
    obtain ⟨x,hx⟩:=Function.ne_iff.mp hne
    let S₁:=S.filter (fun f=>f x=v x)
    let S₂:=S.filter (fun f=>f x=z x)
    have hs₁:S₁.Nonempty:=⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
    have hs₂:S₂.Nonempty:=⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
    have hl₁:2^(d+1)≤S₁.card:=ih S₁ hs₁ (fun a ha=>hnz a (mem_filter.mp ha).1) (fiber_marginal_zero h x (v x))
    have hl₂:2^(d+1)≤S₂.card:=ih S₂ hs₂ (fun a ha=>hnz a (mem_filter.mp ha).1) (fiber_marginal_zero h x (z x))
    have hd:Disjoint S₁ S₂:=by
      apply disjoint_left.mpr
      intro a ha hb
      exact hx ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
    have hsub:S₁∪S₂⊆S:=union_subset (filter_subset _ _) (filter_subset _ _)
    have hcard:=card_le_card hsub
    rw [card_union_of_disjoint hd] at hcard
    rw [show d+1+1=d+1+1 by rfl,pow_succ]
    omega

end
end GenusTutteStep
