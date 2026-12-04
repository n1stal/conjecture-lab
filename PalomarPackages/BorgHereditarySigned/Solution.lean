module

public import BorgProof
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators

namespace BorgRegistry

/-- Grouped literal Borg results: the 2012 hereditary cross-intersection
sum and product bounds (including sharpness), and the 2007/2009 arbitrary
signed-set EKR and strict classification. All signed rows are actual finite
sets of ground-label pairs, and the empty base contributes no signed rows,
as in the original source. No abstract weighted or spectral premise. -/
theorem palomar_main_result :
  (∀ (n k : ℕ) (D : Finset (Finset (Fin n))),
    (∀ ⦃A B : Finset (Fin n)⦄, A ∈ D → B ⊆ A → B ∈ D) →
    D.Nonempty → D ≠ {∅} → 1 ≤ k →
    let M : ℕ := Finset.univ.sup fun x : Fin n => (D.filter fun A => x ∈ A).card
    let good : (Fin k → Finset (Finset (Fin n))) → Prop := fun A =>
      ∀ i j, i ≠ j → ∀ X ∈ A i, ∀ Y ∈ A j, (X ∩ Y).Nonempty
    (∀ A : Fin k → Finset (Finset (Fin n)), (∀ i, A i ⊆ D) → good A →
      (∑ i : Fin k, (A i).card) ≤ max (k * M) D.card) ∧
    (∃ A : Fin k → Finset (Finset (Fin n)), (∀ i, A i ⊆ D) ∧ good A ∧
      (∑ i : Fin k, (A i).card) = max (k * M) D.card) ∧
    (n + 1 ≤ k → ∀ A : Fin k → Finset (Finset (Fin n)),
      (∀ i, A i ⊆ D) → good A → (∑ i : Fin k, (A i).card) ≤ k * M) ∧
    (2 ≤ k → ∀ A : Fin k → Finset (Finset (Fin n)),
      (∀ i, A i ⊆ D) → good A → (∏ i : Fin k, (A i).card) ≤ M ^ k) ∧
    (∃ A : Fin k → Finset (Finset (Fin n)), (∀ i, A i ⊆ D) ∧ good A ∧
      (∏ i : Fin k, (A i).card) = M ^ k)) ∧
  (∀ (n k : ℕ) [NeZero k], 2 ≤ k → ∀ (D : Finset (Finset (Fin n))),
    let SF : Finset (Finset (Fin n × ZMod k)) :=
      (D.erase ∅).biUnion (fun A =>
        (Finset.univ : Finset (Fin n → ZMod k)).image (fun x => A.image (fun i => (i,x i))))
    let signedStar : Fin n → ZMod k → Finset (Finset (Fin n × ZMod k)) :=
      fun i a => SF.filter (fun X => (i,a) ∈ X)
    let M : ℕ := Finset.univ.sup fun i : Fin n => (signedStar i 0).card
    let intersecting : Finset (Finset (Fin n × ZMod k)) → Prop :=
      fun I => ∀ X ∈ I, ∀ Y ∈ I, (X ∩ Y).Nonempty
    (∀ I : Finset (Finset (Fin n × ZMod k)), I ⊆ SF → intersecting I → I.card ≤ M) ∧
    (0 < M →
      (∃ i : Fin n, (signedStar i 0).card = M) ∧
      ((¬ ∀ I : Finset (Finset (Fin n × ZMod k)), I ⊆ SF → intersecting I →
        I.card = M → ∃ i : Fin n, ∃ a : ZMod k, I = signedStar i a) ↔
        (k = 2 ∧ ∃ i j l : Fin n, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
          (∀ A ∈ D, i ∈ A ↔ j ∈ A) ∧ (∀ A ∈ D, i ∈ A ↔ l ∈ A) ∧
          (signedStar i 0).card = M)))) :=
  by
    refine ⟨?_, ?_⟩
    · intro n k D hD hne hn hk
      have hb : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      simpa only [BorgCross.Hereditary, BorgCross.Crosswise, BorgCross.Cross,
        BorgCross.M, BorgCross.star, Fintype.card_fin] using
        (BorgCross.borg_conjectures (α := Fin n) (β := Fin k) D hD hne hn hb)
    · intro n k inst hk D
      have hbase :
          (BorgSigned.Model.baseGraphs (α := Fin n) (κ := ZMod k)) =
            (fun A : Finset (Fin n) =>
              (Finset.univ : Finset (Fin n → ZMod k)).image
                (fun x => A.image (fun i => (i,x i)))) := by
        funext A
        rfl
      have hsigned :
          BorgSigned.Model.signed (κ := ZMod k) D =
            (D.erase ∅).biUnion (fun A =>
              (Finset.univ : Finset (Fin n → ZMod k)).image
                (fun x => A.image (fun i => (i,x i)))) := by
        change (D.erase ∅).biUnion (BorgSigned.Model.baseGraphs
          (α := Fin n) (κ := ZMod k)) = _
        exact congrArg (fun f : Finset (Fin n) → Finset (Finset (Fin n × ZMod k)) =>
          (D.erase ∅).biUnion f) hbase
      simpa only [BorgSigned.Model.star, BorgSigned.Model.largestStar, hsigned,
        BorgSigned.Model.Intersecting, BorgSigned.Strict.StrictEKR,
        BorgSigned.Strict.IsStar, BorgSigned.Strict.sameIncidence] using
        (BorgSigned.borg_signed_2007_2009 (α := Fin n) k hk D)

#print axioms palomar_main_result

end BorgRegistry
