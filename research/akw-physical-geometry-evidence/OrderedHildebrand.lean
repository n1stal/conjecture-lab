import EndpointFibre
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace AKW
noncomputable section
open scoped BigOperators

/-- Unordered distinct Schmidt pairs, represented uniquely by i<j. -/
abbrev Pair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
abbrev PosSlot (m : ℕ) := Fin m ⊕ Pair m
abbrev Head (m : ℕ) := Fin (Fintype.card (Pair m))
abbrev Tail (m : ℕ) := Fin (Fintype.card (PosSlot m))
abbrev HT (m : ℕ) := Head m ⊕ Tail m

/-- Positive pure-partial-transpose eigenvalue slots: squares and positive pair products. -/
def qpos {m : ℕ} (v : Fin m → ℝ) : PosSlot m → ℝ :=
  Sum.elim (fun i => v i * v i) (fun ij => v ij.1.1 * v ij.1.2)

/-- The exact ordered Hildebrand condition, in the split head/tail indexing of AKW §5.1.
The arbitrary bijections fill every negative and positive slot; for v>=0 the spectral
rearrangement minimum never uses a discarded middle coordinate on a nonzero slot. -/
def orderedHildebrand {m : ℕ} (x : HT m → ℝ) : Prop :=
  ∀ (v : Fin m → ℝ), (∀ i, 0 ≤ v i) →
  ∀ (neg : Pair m ≃ Head m) (pos : PosSlot m ≃ Tail m),
    (∑ ij : Pair m, x (.inl (neg ij)) * (v ij.1.1 * v ij.1.2)) ≤
    ∑ p : PosSlot m, x (.inr (pos p)) * qpos v p

def orderedCoreCone (m : ℕ) : Set (HT m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧
       Antitone (fun i : Head m => x (.inl i)) ∧
       Antitone (fun i : Tail m => x (.inr i)) ∧
       (∀ (i : Head m) (j : Tail m), x (.inr j) ≤ x (.inl i)) ∧
       orderedHildebrand x}

theorem orderedCore_scale (m : ℕ) : PosScale (orderedCoreCone m) := by
  intro x hx t ht
  rcases hx with ⟨hn, hh, hl, hb, hp⟩
  refine ⟨fun i => mul_nonneg ht.le (hn _), fun i j hij => mul_le_mul_of_nonneg_left (hh hij) ht.le,
    fun i j hij => mul_le_mul_of_nonneg_left (hl hij) ht.le,
    fun i j => mul_le_mul_of_nonneg_left (hb i j) ht.le, ?_⟩
  intro v hv neg pos
  simpa only [Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (hp v hv neg pos) ht.le

theorem pair_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Fintype.card (Pair m) :=
  Fintype.card_pos_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; decide⟩⟩

theorem posslot_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Fintype.card (PosSlot m) :=
  Fintype.card_pos_iff.mpr ⟨.inl ⟨0, by omega⟩⟩

def lastHead {m : ℕ} (hm : 2 ≤ m) : HT m :=
  .inl ⟨Fintype.card (Pair m) - 1, by have := pair_pos hm; omega⟩
def firstTail {m : ℕ} (hm : 2 ≤ m) : HT m :=
  .inr ⟨0, posslot_pos hm⟩

/-- Trace-one ordered square Hildebrand spectra. -/
def orderedSquare (m : ℕ) := slice (orderedCoreCone m)

/-- Trace-one ordered rectangular Hildebrand spectra: m(n-m) middle slots of actual
zero Schmidt weight, between the last head and first tail. The order of the sum
type's constructors is not being used as the spectral order: it is head, middle, tail. -/
def orderedRectangle (m n : ℕ) (hm : 2 ≤ m) :
    Set (HT m ⊕ Fin (m * (n-m)) → ℝ) :=
  slice (fibreCone (orderedCoreCone m) (firstTail hm) (lastHead hm))

theorem orderedHildebrand_padding_converse {m n : ℕ} (hm : 2 ≤ m) (_hmn : m ≤ n)
    {x : HT m ⊕ Fin (m*(n-m)) → ℝ} (hx : x ∈ orderedRectangle m n hm)
    (he : normed (core x) ∈ (orderedSquare m).extremePoints ℝ)
    (hfill : ∀ j, mid x j = core x (lastHead hm) ∨ mid x j = core x (firstTail hm)) :
    x ∈ (orderedRectangle m n hm).extremePoints ℝ := by
  apply fibre_extreme_of_core_extreme (orderedCore_scale m) (fun _ h => h.1) hx he
  exact fun j => (hfill j).symm

#print axioms orderedHildebrand_padding_converse
end
end AKW
