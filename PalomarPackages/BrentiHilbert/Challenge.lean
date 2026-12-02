module
public import Mathlib.RingTheory.Binomial
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
open Polynomial Finset
namespace FMPAlgebra
noncomputable def chooseP (a : ℤ) (k : ℕ) : ℚ[X] :=
  Ring.choose (X + C (a : ℚ)) k
end FMPAlgebra

namespace BrentiHilbert
noncomputable def B (d : ℕ) (s : ℤ) : ℚ[X] := FMPAlgebra.chooseP (d+s) d

noncomputable def macTerm (i a : ℕ) : ℚ[X] := B (i+1) (-1)-B (i+1) (-(a:ℤ)-1)

def MacaulayAt (d : ℕ) (P : ℚ[X]) : Prop :=
  ∃ m : ℕ→ℕ, (∀ i j,i≤j→j≤d→m j≤m i) ∧
    P=∑ i∈range (d+1),macTerm i (m i)

abbrev Cell (μ : YoungDiagram) := ↥μ.cells

abbrev Standard (μ : YoungDiagram) :=
  {r : Cell μ ≃ Fin μ.card // Monotone r}

theorem standard_finite (μ : YoungDiagram) : Finite (Standard μ) := inferInstance

noncomputable instance (μ : YoungDiagram) : Fintype (Standard μ) := @Fintype.ofFinite (Standard μ) (standard_finite μ)

def rowAt (μ : YoungDiagram) (T : Standard μ) (i : Fin μ.card) : ℕ :=
  (T.val.symm i).val.1

theorem nextIdx_bound (μ : YoungDiagram) (i : Fin (μ.card-1)) : i.val+1 < μ.card := Nat.lt_sub_iff_add_lt.mp i.isLt

def nextIdx (μ : YoungDiagram) (i : Fin (μ.card-1)) : Fin μ.card :=
  ⟨i.val+1,nextIdx_bound μ i⟩

theorem prevIdx_bound (μ : YoungDiagram) (i : Fin (μ.card-1)) : i.val < μ.card := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le μ.card 1)

def prevIdx (μ : YoungDiagram) (i : Fin (μ.card-1)) : Fin μ.card :=
  ⟨i.val,prevIdx_bound μ i⟩

def Descends (μ : YoungDiagram) (T : Standard μ) (i : Fin (μ.card-1)) : Prop :=
  rowAt μ T (prevIdx μ i)<rowAt μ T (nextIdx μ i)

instance (μ : YoungDiagram) (T : Standard μ) (i : Fin (μ.card-1)) : Decidable (Descends μ T i) :=
  Nat.decLt (rowAt μ T (prevIdx μ i)) (rowAt μ T (nextIdx μ i))

def descentSet (μ : YoungDiagram) (T : Standard μ) : Finset (Fin (μ.card-1)) :=
  Finset.univ.filter (Descends μ T)

def desc (μ : YoungDiagram) (T : Standard μ) : ℕ := (descentSet μ T).card

def MathlibSSYT (μ : YoungDiagram) (q : ℕ) :=
  {T : SemistandardYoungTableau μ // ∀ i j,(i,j)∈μ → T i j<q}

noncomputable def schurSpecialization (μ : YoungDiagram) : ℚ[X] :=
  ∑ T : Standard μ,B μ.card (-(desc μ T:ℤ))

theorem specialization_eval_all (μ:YoungDiagram) (x:ℕ) :
    (schurSpecialization μ).eval (x:ℚ)=Nat.card (MathlibSSYT μ (x+1)) := by sorry

theorem specialization_integer (μ:YoungDiagram) (t:ℤ) :
    ∃ z:ℤ,(schurSpecialization μ).eval (t:ℚ)=z := by sorry

theorem specialization_degree (μ:YoungDiagram) :
    (schurSpecialization μ).natDegree=μ.card := by sorry

theorem brenti_conjecture_5_7 (μ:YoungDiagram) (hn:7≤μ.card) :
    MacaulayAt μ.card (schurSpecialization μ) ↔ 4≤μ.rowLen 0+μ.rowLen 1 := by sorry
end BrentiHilbert
