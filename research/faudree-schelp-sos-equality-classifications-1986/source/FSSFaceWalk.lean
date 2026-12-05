module
public import FSSIntervals
public import FSSInputPaths
@[expose] public section
namespace FSS1986

open Finset
open scoped Classical

/-- For an interval [s,s+k), replacing its first by the next endpoint
requires changing one of these two input coordinates. -/
def LabelRule {q : ℕ} {Q : Fin q → Type*} (k : ℕ)
    (L : (∀ i,Q i) → Fin q) : Prop :=
  ∀ x y i, SameOff x y i →
    L y=L x ∨
    (L y=cyc (L x) 1 ∧ (i=L x ∨ i=cyc (L x) k)) ∨
    (L x=cyc (L y) 1 ∧ (i=L y ∨ i=cyc (L y) k))

private theorem far_not_near {q d : ℕ} (hq : 5≤q) (hd : 2≤d ∧ d≤3)
    (s : Fin q) :
    ¬ (cyc s d=s ∨ cyc s d=cyc s 1 ∨ s=cyc (cyc s d) 1) := by
  intro h
  rcases h with h|h|h
  · have he : cyc s d=cyc s 0 := by simpa using h
    have := cyc_inj_lt s (by omega : d<q) (by omega : 0<q) he
    omega
  · have := cyc_inj_lt s (by omega : d<q) (by omega : 1<q) h
    omega
  · rw [cyc_add] at h
    have he : cyc s 0=cyc s (d+1) := by simpa using h
    have := cyc_inj_lt s (by omega : 0<q) (by omega : d+1<q) he
    omega

private theorem adjacent_trigger_disjoint {q k : ℕ} (hk : 2≤k)
    (hkl : k+2≤q) (s : Fin q) {j : Fin q}
    (hj : j=s ∨ j=cyc s k) :
    ¬ (j=cyc s 1 ∨ j=cyc (cyc s 1) k) := by
  intro h
  rw [cyc_add] at h
  rcases hj with hj|hj <;> rw [hj] at h <;> rcases h with h|h
  · have he : cyc s 0=cyc s 1 := by simpa using h
    have := cyc_inj_lt s (by omega : 0<q) (by omega : 1<q) he
    omega
  · have he : cyc s 0=cyc s (1+k) := by simpa using h
    have := cyc_inj_lt s (by omega : 0<q) (by omega : 1+k<q) he
    omega
  · have := cyc_inj_lt s (by omega : k<q) (by omega : 1<q) h
    omega
  · have := cyc_inj_lt s (by omega : k<q) (by omega : 1+k<q) h
    omega

private theorem adjacent_trigger_disjoint_rev {q k : ℕ} (hk : 2≤k)
    (hkl : k+2≤q) {s t j : Fin q} (hst : s=cyc t 1)
    (hj : j=s ∨ j=cyc s k) :
    ¬ (j=t ∨ j=cyc t k) := by
  intro h
  exact adjacent_trigger_disjoint hk hkl t h (by simpa [hst] using hj)

/-- A nonconstant interval-label transition persists under simultaneous
change of any third input outside the transition's two endpoint labels.
This square argument avoids a global discrete winding construction. -/
theorem label_transition_square {q k : ℕ} {Q : Fin q → Type*}
    (hq : 5≤q) (L : (∀ i,Q i) → Fin q) (hL : LabelRule k L)
    {x x' y y' : ∀i,Q i} {i j : Fin q} {s : Fin q}
    (hx : L x=s) (hx' : L x'=cyc s 1)
    (hxy : SameOff x y j) (hx'y' : SameOff x' y' j)
    (hyy' : SameOff y y' i)
    (hj : j≠s ∧ j≠cyc s k) :
    L y=s ∧ L y'=cyc s 1 := by
  have hleft : L y=s ∨ cyc (L y) 1=s := by
    rcases hL x y j hxy with h|h|h
    · exact Or.inl (h.trans hx)
    · rcases h.2 with h|h
      · exact (hj.1 (h.trans hx)).elim
      · exact (hj.2 (by simpa [hx] using h)).elim
    · exact Or.inr (h.1.symm.trans hx)
  have hright : L y'=cyc s 1 ∨ L y'=cyc s 2 := by
    rcases hL x' y' j hx'y' with h|h|h
    · exact Or.inl (h.trans hx')
    · right
      rw [h.1,hx',cyc_add]
    · have hh : cyc (L y') 1=cyc s 1 := h.1.symm.trans hx'
      have he : L y'=s := (cyc_inj_start (l:=q) 1) hh
      rcases h.2 with h|h
      · exact (hj.1 (h.trans he)).elim
      · exact (hj.2 (by simpa [he] using h)).elim
  have hnear : L y'=L y ∨ L y'=cyc (L y) 1 ∨
      L y=cyc (L y') 1 := by
    rcases hL y y' i hyy' with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  rcases hleft with hleft|hleft
  · rcases hright with hright|hright
    · exact ⟨hleft,hright⟩
    · exfalso
      apply far_not_near hq (d:=2) (by omega) s
      simpa [hleft,hright] using hnear
  · rcases hright with hright|hright
    · have he : L y'=cyc (L y) 2 := by
        rw [hright,←hleft,cyc_add]
      exfalso
      exact far_not_near hq (d:=2) (by omega) (L y)
        (by simpa [he] using hnear)
    · have he : L y'=cyc (L y) 3 := by
        rw [hright,←hleft,cyc_add]
      exfalso
      exact far_not_near hq (d:=3) (by omega) (L y)
        (by simpa [he] using hnear)

private theorem label_pair_update_closed {q k : ℕ} {Q : Fin q → Type*}
    (hk : 2≤k) (hkl : k+2≤q) (L : (∀i,Q i) → Fin q)
    (hL : LabelRule k L) (s : Fin q) {x y : ∀i,Q i} {j : Fin q}
    (hj : j=s ∨ j=cyc s k) (hxy : SameOff x y j)
    (hx : L x=s ∨ L x=cyc s 1) : L y=s ∨ L y=cyc s 1 := by
  rcases hx with hx|hx
  · rcases hL x y j hxy with h|h|h
    · exact Or.inl (h.trans hx)
    · exact Or.inr (by simpa [hx] using h.1)
    · exact (adjacent_trigger_disjoint_rev hk hkl
        (h.1.symm.trans hx).symm hj h.2).elim
  · rcases hL x y j hxy with h|h|h
    · exact Or.inr (h.trans hx)
    · have hh : j=cyc s 1 ∨ j=cyc (cyc s 1) k := by simpa [hx] using h.2
      exact (adjacent_trigger_disjoint hk hkl s hj hh).elim
    · exact Or.inl ((cyc_inj_start (l:=q) 1) (h.1.symm.trans hx))

/-- From one changing adjacent transition, all labels are confined to its
two adjacent values, first by propagation outside its trigger pair, then
by closure under changes inside it. -/
theorem label_pair_range_from_transition {q k : ℕ} {Q : Fin q → Type*}
    (hq : 5≤q) (hk : 2≤k) (hkl : k+2≤q)
    (L : (∀i,Q i) → Fin q) (hL : LabelRule k L)
    {x x' : ∀i,Q i} {i s : Fin q}
    (hxx' : SameOff x x' i) (hx : L x=s) (hx' : L x'=cyc s 1) :
    ∀ y, L y=s ∨ L y=cyc s 1 := by
  classical
  intro y
  let E : Finset (Fin q) := {s,cyc s k}
  have hpersist : ∀ S : Finset (Fin q), (∀ j∈S,j∉E) →
      L (patch x y S)=s ∧ L (patch x' y S)=cyc s 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using And.intro hx hx'
    | @insert j S hj ih =>
        intro hS
        have hi := ih (fun a ha => hS a (mem_insert_of_mem ha))
        have hnot := hS j (mem_insert_self _ _)
        have hnot' : j≠s ∧ j≠cyc s k := by simpa [E] using hnot
        exact label_transition_square hq L hL hi.1 hi.2
          (patch_insert_sameOff x y S j) (patch_insert_sameOff x' y S j)
          (patch_sameOff hxx' y (insert j S)) hnot'
  let z := patch x y (univ \ E)
  have hz : L z=s := (hpersist (univ \ E)
    (fun j hj => (mem_sdiff.mp hj).2)).1
  have hc : L (patch z y E)=s ∨ L (patch z y E)=cyc s 1 := by
    apply patch_preserves (fun u => L u=s ∨ L u=cyc s 1)
      z y E (Or.inl hz)
    intro j hj u v huv hu
    apply label_pair_update_closed hk hkl L hL s (by simpa [E] using hj) huv hu
  have he : patch z y E=y := by
    funext j
    by_cases hj : j∈E <;> simp [patch,z,hj]
  simpa [he] using hc

theorem label_pair_range {q k : ℕ} {Q : Fin q → Type*}
    (hq : 5≤q) (hk : 2≤k) (hkl : k+2≤q)
    (L : (∀i,Q i) → Fin q) (hL : LabelRule k L) (x0 : ∀i,Q i) :
    ∃ s : Fin q, ∀ x, L x=s ∨ L x=cyc s 1 := by
  classical
  by_cases hc : ∀x, L x=L x0
  · exact ⟨L x0,fun x => Or.inl (hc x)⟩
  have htr : ∃ x y i, SameOff x y i ∧ L x ≠ L y := by
    by_contra! h
    apply hc
    intro x
    apply depends_only L ∅
    · intro i _ a b hab
      exact h a b i hab
    · simp
  obtain ⟨x,y,i,hxy,hne⟩ := htr
  rcases hL x y i hxy with h|h|h
  · exact (hne h.symm).elim
  · exact ⟨L x,label_pair_range_from_transition hq hk hkl L hL
      hxy rfl h.1⟩
  · have hyx : SameOff y x i := fun j hj => (hxy j hj).symm
    exact ⟨L y,label_pair_range_from_transition hq hk hkl L hL
      hyx rfl h.1⟩

end FSS1986
