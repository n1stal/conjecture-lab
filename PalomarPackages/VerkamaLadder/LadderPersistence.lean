module

public import LadderChain

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace D5.S3.Combinatorics.Permutation.Verkama62Local

def TerminalChain.keep {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    {r : ℕ} (t : TerminalChain π S r) (z : Fin n)
    (h₁ : π z ≤ π t.y) (h₂ : z ≤ t.x) : TerminalChain π (insert z S) r where
  T := t.T
  y := t.y
  x := t.x
  chain := t.chain
  sub := fun i hi => Finset.mem_insert_of_mem (t.sub hi)
  top := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h₁
    · exact t.top _ hi
  right := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h₂
    · exact t.right _ hi

def terminalOfDouble {n : ℕ} {π : Equiv.Perm (Fin n)} {S T : Finset (Fin n)}
    {r : ℕ} (e : Double π T) (c : LadderChain π r T e.y e.x)
    (hsub : T ⊆ S) (hu : e.u ∈ S) (hv : e.v ∈ S)
    (htop : ∀ i ∈ S, π i ≤ π e.u) (hright : ∀ i ∈ S, i ≤ e.v) :
    TerminalChain π S (r+1) where
  T := insert e.u (insert e.v T)
  y := e.u
  x := e.v
  chain := LadderChain.step e c
  sub := by
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact hu
    · exact hv
    · exact hsub hi
  top := htop
  right := hright

/-- A single degree-two insertion preserves the entire terminal ladder, not
just a square: if it is a new extreme, it replaces the prior extreme in
the last double ear. The chosen points of all earlier rungs are unchanged. -/
theorem FreshChain.singleton {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} {r : ℕ} (t : FreshChain π S r) (z : Fin n)
    (hz : z ∉ S) (hd : (neighbours π S z).card = 2) :
    Nonempty (TerminalChain π (insert z S) (r+1)) := by
  let d := t.e
  let f := d.fresh
  have hS : ∀ i ∈ t.oldS, i ∈ S := by
    intro i hi
    rw [t.seq]
    simp [hi]
  have huS : d.u ∈ S := (congrArg (fun T : Finset (Fin n) => d.u ∈ T) t.seq).mpr (by simp [d])
  have hvS : d.v ∈ S := (congrArg (fun T : Finset (Fin n) => d.v ∈ T) t.seq).mpr (by simp [d])
  have hxS : d.x ∈ S := hS _ d.hx
  have hyS : d.y ∈ S := hS _ d.hy
  have htop : ∀ i ∈ S, π i ≤ π d.u := t.toTerminal.top
  have hright : ∀ i ∈ S, i ≤ d.v := t.toTerminal.right
  have hfRight : ∀ i ∈ S, i ≤ d.u ∨ i = d.x ∨ i = d.v := by
    intro i hi
    rw [t.seq] at hi
    exact f.right _ hi
  have hfTop : ∀ i ∈ S, π i ≤ π d.v ∨ i = d.y ∨ i = d.u := by
    intro i hi
    rw [t.seq] at hi
    exact f.top _ hi
  have he := t.oldChain.endpoints
  let e := d.restrict t.sub he.2.1 he.1
  have hzT : z ∉ t.T := fun h => hz (hS _ (t.sub h))
  have hTsub : t.T ⊆ insert z S := fun i hi => Finset.mem_insert_of_mem (hS _ (t.sub hi))
  by_cases hmax : π d.u < π z
  · have hall (i : Fin n) (hi : i ∈ S) : π i < π z :=
      (htop i hi).trans_lt hmax
    have hfilter : neighbours π S z = S.filter (fun i => z.val < i.val) := by
      ext i
      simp only [neighbours, Finset.mem_filter]
      constructor
      · rintro ⟨hi, h | h⟩
        · have := hall i hi
          omega
        · exact ⟨hi,h.1⟩
      · rintro ⟨hi,h⟩
        exact ⟨hi,Or.inr ⟨h,hall _ hi⟩⟩
    have hcut := cutoff_two S Fin.val d.u d.x d.v z.val huS hxS hvS
      d.hux d.hxv hfRight
      (by intro i hi hh; exact hz (Fin.ext hh ▸ hi)) (by rw [← hfilter]; exact hd)
    let e' : Double π t.T := {
      e with
      u := z
      hu := hzT
      hux := hcut.2
      hyu := e.hyu.trans hmax
      old_left := fun i hi hn => (e.old_left i hi hn).trans hcut.1
    }
    refine ⟨terminalOfDouble e' t.oldChain hTsub (by simp [e']) (Finset.mem_insert_of_mem hvS) ?_ ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact le_rfl
      · exact (hall _ hi).le
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact (hcut.2.trans d.hxv).le
      · exact hright _ hi
  · by_cases hr : d.v < z
    · have hall (i : Fin n) (hi : i ∈ S) : i < z :=
        (hright i hi).trans_lt hr
      have hfilter : neighbours π S z = S.filter (fun i => (π z).val < (π i).val) := by
        ext i
        simp only [neighbours, Finset.mem_filter]
        constructor
        · rintro ⟨hi,h|h⟩
          · exact ⟨hi,h.2⟩
          · have := hall i hi
            omega
        · rintro ⟨hi,h⟩
          exact ⟨hi,Or.inl ⟨hall _ hi,h⟩⟩
      have hcut := cutoff_two S (fun i => (π i).val) d.v d.y d.u (π z).val
        hvS hyS huS d.hvy d.hyu hfTop
        (by intro i hi hh; exact hz (π.injective (Fin.ext hh) ▸ hi))
        (by rw [← hfilter]; exact hd)
      let e' : Double π t.T := {
        e with
        v := z
        hv := hzT
        hxv := e.hxv.trans hr
        hvy := hcut.2
        old_below := fun i hi hn => (e.old_below i hi hn).trans hcut.1
      }
      refine ⟨terminalOfDouble e' t.oldChain hTsub (Finset.mem_insert_of_mem huS) (by simp [e']) ?_ ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact (hcut.2.trans d.hyu).le
        · exact htop _ hi
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_rfl
        · exact (hall _ hi).le
    · exact ⟨t.toTerminal.keep z (le_of_not_gt hmax) (le_of_not_gt hr)⟩

end D5.S3.Combinatorics.Permutation.Verkama62Local
