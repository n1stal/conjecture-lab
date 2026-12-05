module
public import DEF1978Base

@[expose] public section
namespace DezaErdosFrankl1978

/-- The twelve distinct special-part patterns of the two trimmed sunflower
systems and the exceptional star. Grouping by the number of used pairs
makes the literal count transparent (2, 7, 2, 1). -/
abbrev Pattern := Fin 2 ⊕ (Fin 7 ⊕ (Fin 2 ⊕ Fin 1))

def patternWeight : Pattern → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

/-- Actual subsets of the eight special points (indexed zero-based).
The common pattern of all eight points is included only once. -/
def basePattern : Pattern → Finset (Fin 8)
  | .inl i => if i=0 then {0,1} else {2,3}
  | .inr (.inl i) =>
    match i.val with
    | 0 => {0,1,2,4}
    | 1 => {0,1,3,5}
    | 2 => {0,1,6,7}
    | 3 => {0,2,3,6}
    | 4 => {1,2,3,7}
    | 5 => {2,3,4,5}
    | _ => {0,1,2,3}
  | .inr (.inr (.inl i)) =>
    if i=0 then {0,1,2,3,4,5} else {0,1,2,3,6,7}
  | .inr (.inr (.inr _)) => Finset.univ

theorem basePattern_card : ∀ i : Pattern, (basePattern i).card=2+2*patternWeight i := by
  decide

theorem basePattern_injective : Function.Injective basePattern := by
  change ∀ i j : Pattern, basePattern i=basePattern j → i=j
  decide

/-- Good overlap of special patterns means an even positive cardinality;
regular blocks will add an even number of common points. -/
def baseGood (i j : Pattern) : Prop :=
  2≤(basePattern i ∩ basePattern j).card ∧
    (basePattern i ∩ basePattern j).card % 2=0

instance (i j : Pattern) : Decidable (baseGood i j) := inferInstanceAs
  (Decidable (2≤(basePattern i ∩ basePattern j).card ∧
    (basePattern i ∩ basePattern j).card % 2=0))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
/-- Verification of the finite special-pattern gadget only. This lemma
allows repeated patterns; later actual rows are distinct by their regular
blocks, and no finite bound on r or on the ground-set size is involved. -/
theorem baseGood_triple : ∀ i j l : Pattern,
    baseGood i j ∨ baseGood i l ∨ baseGood j l := by
  decide

end DezaErdosFrankl1978
