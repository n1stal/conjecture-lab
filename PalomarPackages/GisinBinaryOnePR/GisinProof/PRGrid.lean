module
public import GisinProof.PRWinding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

open scoped BigOperators
namespace AllPartialPR
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

/-- R+1 rows, C+1 columns. Last-column settings are the outcome reversals
    of mirrored first-column settings, not independently selectable inputs. -/
structure GridWire (R C : ℕ) where
  v : ℕ → ℕ → Wire
  pole : Wire
  opposite : ∀ r ≤ R, v r C = flip (v (R-r) 0)

def rowAlice (r : ℕ) : Bool := decide (r%2=0)

theorem rowAlice_next (r : ℕ) : rowAlice (r+1) = !rowAlice r := by
  unfold rowAlice
  by_cases h : r%2=0
  · simp [h,show (r+1)%2≠0 by omega]
  · simp [h,show (r+1)%2=0 by omega]

theorem rowAlice_mirror {R r : ℕ} (hR : R%2=0) (hr:r≤R) :
    rowAlice (R-r) = rowAlice r := by
  unfold rowAlice
  by_cases h : r%2=0
  · simp [h,show (R-r)%2=0 by omega]
  · simp [h,show (R-r)%2≠0 by omega]

def rowBad {R C : ℕ} (g : GridWire R C) (r : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (C+1), badCount (g.v r j) (g.v (r+1) j)) +
  (∑ j ∈ Finset.range C,
    (badCount (g.v r j) (g.v (r+1) (j+1)) +
     badCount (g.v r (j+1)) (g.v (r+1) j)))

def endBad {R C : ℕ} (g : GridWire R C) (j : ℕ) : ℕ :=
  neqCount (flip g.pole) (g.v 0 j) + neqCount (g.v R j) g.pole

def badTotal {R C : ℕ} (g : GridWire R C) : ℕ :=
  (∑ r ∈ Finset.range R, rowBad g r) +
  (∑ j ∈ Finset.range (C+1), endBad g j)

theorem nat_sum_zero_point {n : ℕ} {f : ℕ → ℕ}
    (h : ∑ i ∈ Finset.range n, f i = 0) {i : ℕ} (hi : i<n) : f i=0 := by
  have hle : f i ≤ ∑ j ∈ Finset.range n, f j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_range.mpr hi)
  omega

theorem grid_events_zero {R C : ℕ} (g : GridWire R C) (h : badTotal g=0) :
    (∀ r<R, ∀ j≤C, badCount (g.v r j) (g.v (r+1) j)=0) ∧
    (∀ r<R, ∀ j<C,
      badCount (g.v r j) (g.v (r+1) (j+1))=0 ∧
      badCount (g.v r (j+1)) (g.v (r+1) j)=0) ∧
    (∀ j≤C, neqCount (flip g.pole) (g.v 0 j)=0 ∧
      neqCount (g.v R j) g.pole=0) := by
  unfold badTotal at h
  have hr : ∑ r ∈ Finset.range R, rowBad g r = 0 := by omega
  have he : ∑ j ∈ Finset.range (C+1), endBad g j = 0 := by omega
  have hrow : ∀ r<R, rowBad g r=0 := fun r h => nat_sum_zero_point hr h
  constructor
  · intro r hr' j hj
    have h0 := hrow r hr'
    unfold rowBad at h0
    have hv : ∑ k ∈ Finset.range (C+1), badCount (g.v r k) (g.v (r+1) k)=0 := by omega
    exact nat_sum_zero_point hv (by omega)
  constructor
  · intro r hr' j hj
    have h0 := hrow r hr'
    unfold rowBad at h0
    have hd : ∑ k ∈ Finset.range C,
      (badCount (g.v r k) (g.v (r+1) (k+1))+
       badCount (g.v r (k+1)) (g.v (r+1) k))=0 := by omega
    have hz := nat_sum_zero_point hd hj
    omega
  · intro j hj
    have h0 := nat_sum_zero_point he (show j<C+1 by omega)
    unfold endBad at h0
    omega

theorem chain_le {R : ℕ} {f : ℕ → ℕ}
    (h : ∀ i<R, f i≤f (i+1)) {i j : ℕ} (hi:i≤j) (hj:j≤R) : f i≤f j := by
  induction j with
  | zero => have e : i=0 := by omega
            subst i
            exact le_rfl
  | succ j ih =>
    by_cases he:i=j+1
    · subst i
      exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h j (by omega))

theorem pole_plus_if_zero {R C : ℕ} (g : GridWire R C)
    (hR : R%2=0) (hz : badTotal g=0) : plusCount g.pole=2 := by
  obtain ⟨hv,hd,he⟩ := grid_events_zero g hz
  have hmono (j : ℕ) (hj:j≤C) :
      ∀ r<R, plusCount (g.v r j)≤plusCount (g.v (r+1) j) :=
    fun r hr => bad_zero_le _ _ (hv r hr j hj)
  have hstart (j : ℕ) (hj:j≤C) :
      plusCount (g.v 0 j) = 2-plusCount g.pole := by
    have hh := neq_zero_eq _ _ (he j hj).1
    rw [plus_flip] at hh
    exact hh.symm
  have hend (j : ℕ) (hj:j≤C) :
      plusCount (g.v R j) = plusCount g.pole :=
    neq_zero_eq _ _ (he j hj).2
  have h0 : 2-plusCount g.pole≤plusCount g.pole := by
    have hh := chain_le (hmono 0 (by omega)) (i:=0) (j:=R) (by omega) le_rfl
    simpa [hstart 0 (by omega), hend 0 (by omega)] using hh
  have hp2 := plus_le_two g.pole
  by_contra hne
  have hp1 : plusCount g.pole=1 := by omega
  have hall (r j : ℕ) (hr:r≤R) (hj:j≤C) :
      plusCount (g.v r j)=1 := by
    have hl := chain_le (hmono j hj) (i:=0) (j:=r) (by omega) hr
    have hu := chain_le (hmono j hj) (i:=r) (j:=R) hr le_rfl
    rw [hstart j hj,hp1] at hl
    rw [hend j hj,hp1] at hu
    omega
  let code (r j : ℕ) := cycleCode (rowAlice r) (g.v r j)
  let south := cycleCode false (flip g.pole)
  let north := cycleCode false g.pole
  have hflip : plusCount (flip g.pole)=1 := by simp [plus_flip,hp1]
  apply no_grid_winding R C code south north
  · intro r hr j hj
    dsimp [code]
    rw [rowAlice_next]
    exact active_bad_adj _ _ _ (hall r j (by omega) hj)
      (hall (r+1) j (by omega) hj) (hv r hr j hj)
  · intro r hr j hj
    dsimp [code]
    rw [rowAlice_next]
    exact ⟨active_bad_adj _ _ _ (hall r j (by omega) (by omega))
        (hall (r+1) (j+1) (by omega) (by omega)) (hd r hr j hj).1,
      active_bad_adj _ _ _ (hall r (j+1) (by omega) (by omega))
        (hall (r+1) j (by omega) (by omega)) (hd r hr j hj).2⟩
  · intro j hj
    dsimp [south,code]
    have h0a : rowAlice 0=true := by decide
    rw [h0a]
    exact active_neq_adj false _ _ hflip (hall 0 j (by omega) hj) (he j hj).1
  · intro j hj
    dsimp [north,code]
    have ha : rowAlice R=true := by simp [rowAlice,hR]
    rw [ha]
    exact active_neq_adj true _ _ (hall R j le_rfl hj) hp1 (he j hj).2
  · intro r hr
    dsimp [code]
    rw [g.opposite r hr, rowAlice_mirror hR hr]
    exact cycle_flip _ _ (hall (R-r) 0 (by omega) (by omega))
  · dsimp [south,north]
    have hh := cycle_flip false g.pole hp1
    omega

theorem deterministic_bound {R C : ℕ} (g : GridWire R C) (hR:R%2=0) :
    2-plusCount g.pole ≤ 2*badTotal g := by
  by_cases hz:badTotal g=0
  · simp [pole_plus_if_zero g hR hz,hz]
  · omega

theorem deterministic_real_bound {R C : ℕ} (g : GridWire R C) (hR:R%2=0) :
    (2-(plusCount g.pole:ℝ))/2 ≤ (badTotal g:ℝ) := by
  have h := deterministic_bound g hR
  have hcast : ((2-plusCount g.pole : ℕ):ℝ) ≤ (2*badTotal g:ℕ) := by exact_mod_cast h
  rw [Nat.cast_sub (plus_le_two g.pole)] at hcast
  push_cast at hcast
  linarith

theorem weighted_bound {R C K : ℕ} (g:Fin K→GridWire R C) (w:Fin K→ℝ)
    (hw:∀ k,0≤w k) (hR:R%2=0) :
    (∑ k, w k * ((2-(plusCount (g k).pole:ℝ))/2)) ≤
      ∑ k, w k * (badTotal (g k):ℝ) := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left (deterministic_real_bound (g k) hR) (hw k)

/-- Linear averaging and finite sums; counts are exact multiples of two probabilities. -/
theorem weighted_add {K : ℕ} (w:Fin K→ℝ) (a b:Fin K→ℕ) :
    (∑ k,w k * ((a k+b k:ℕ):ℝ)) =
      (∑ k,w k*(a k:ℝ)) + (∑ k,w k*(b k:ℝ)) := by
  push_cast
  simp only [mul_add,Finset.sum_add_distrib]

theorem weighted_sum {K n : ℕ} (w:Fin K→ℝ) (f:Fin K→ℕ→ℕ) :
    (∑ k,w k * ((∑ i∈Finset.range n,f k i:ℕ):ℝ)) =
      ∑ i∈Finset.range n,∑ k,w k*(f k i:ℝ) := by
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem weighted_grid_expand {R C K : ℕ} (g:Fin K→GridWire R C) (w:Fin K→ℝ) :
    (∑ k,w k*(badTotal (g k):ℝ)) =
      (∑ r∈Finset.range R,
        ((∑ j∈Finset.range (C+1),∑ k,w k*(badCount ((g k).v r j) ((g k).v (r+1) j):ℝ))+
        (∑ j∈Finset.range C,
          ((∑ k,w k*(badCount ((g k).v r j) ((g k).v (r+1) (j+1)):ℝ))+
           (∑ k,w k*(badCount ((g k).v r (j+1)) ((g k).v (r+1) j):ℝ))))))+
      (∑ j∈Finset.range (C+1),
        ((∑ k,w k*(neqCount (flip (g k).pole) ((g k).v 0 j):ℝ))+
         (∑ k,w k*(neqCount ((g k).v R j) (g k).pole:ℝ)))) := by
  unfold badTotal rowBad endBad
  rw [weighted_add,weighted_sum,weighted_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    rw [weighted_add,weighted_sum,weighted_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact weighted_add _ _ _
  · apply Finset.sum_congr rfl
    intro j hj
    exact weighted_add _ _ _

#print axioms deterministic_real_bound
end AllPartialPR
