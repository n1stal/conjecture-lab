module
public import CapeProjection
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

open scoped BigOperators
@[expose] public section
namespace CapeZemel
noncomputable section

open Equiv

def fullPairs {n : ℕ} (k l : ℕ) (η : Fin n → ℕ) : Finset (Pair n) := by
  classical
  exact Finset.univ.filter (fun P => shape P k l ∧ weight P = η)

abbrev WeightBasis {n : ℕ} (k l : ℕ) (η : Fin n → ℕ) :=
  ↥(fullPairs k l η)

def allowedWeight {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) : Finset (WeightBasis k l η) := by
  classical
  exact Finset.univ.filter (fun P => allowed w P.val)

theorem pair_switch_full {n : ℕ} {k l : ℕ} {η : Fin n → ℕ} {i j : Fin n}
    {P : Pair n} (hP : P ∈ fullPairs k l η) :
    pairEquiv (Equiv.swap i j) P ∈ fullPairs k l (η ∘ Equiv.swap i j) := by
  simp only [fullPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  obtain ⟨⟨U,V,rfl,hk,hl⟩,hw⟩ := hP
  let σ := Equiv.swap i j
  refine ⟨⟨colEquiv σ U, colEquiv σ V, rfl, (colCard σ U).symm.trans hk,
    (colCard σ V).symm.trans hl⟩, ?_⟩
  ext x
  change weight s(colEquiv σ U,colEquiv σ V) x = η (σ x)
  rw [← hw]
  simp [weight_pair, col_swap_mem, σ]

theorem pair_swap_self {n : ℕ} (i j : Fin n) (P : Pair n) :
    pairEquiv (Equiv.swap i j) (pairEquiv (Equiv.swap i j) P) = P := by
  induction P using Sym2.ind with
  | _ U V =>
    change s(colEquiv (Equiv.swap i j) (colEquiv (Equiv.swap i j) U),
      colEquiv (Equiv.swap i j) (colEquiv (Equiv.swap i j) V)) = s(U,V)
    congr 1
    all_goals ext x; simp [col_swap_mem]

def weightBasisEquiv {n : ℕ} (k l : ℕ) (η : Fin n → ℕ) (i j : Fin n) :
    WeightBasis k l η ≃ WeightBasis k l (η ∘ Equiv.swap i j) where
  toFun P := ⟨pairEquiv (Equiv.swap i j) P.val, pair_switch_full P.property⟩
  invFun P := ⟨pairEquiv (Equiv.swap i j) P.val, by
    have h := pair_switch_full (i := i) (j := j) P.property
    have hη : (η ∘ Equiv.swap i j) ∘ Equiv.swap i j = η := by
      ext x; simp
    rwa [hη] at h⟩
  left_inv P := Subtype.ext (pair_swap_self i j P.val)
  right_inv P := Subtype.ext (pair_swap_self i j P.val)

theorem weightBasis_switch_allowed {n : ℕ} {w : Equiv.Perm (Fin n)}
    {k l : ℕ} {η : Fin n → ℕ} {i j : Fin n} (hij : i < j) (hη : η i < η j)
    {P : WeightBasis k l η} (hP : P ∈ allowedWeight w k l η) :
    weightBasisEquiv k l η i j P ∈ allowedWeight w k l (η ∘ Equiv.swap i j) := by
  simp only [allowedWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  have hp := P.property
  simp only [fullPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h : P.val ∈ permitted w k l η := by
    simp only [permitted, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.1,hp.2,hP⟩
  have h' := pair_switch_permitted hij hη h
  simp only [permitted, Finset.mem_filter, Finset.mem_univ, true_and] at h'
  exact h'.2.2

/-- Exact multigraded relation space, with separate finite basis in each
column multidegree and content. -/
def weightRelation {n : ℕ} (k l : ℕ) (η : Fin n → ℕ) :
    Submodule ℚ (WeightBasis k l η → ℚ) :=
  LinearMap.ker (relationMap (fun P : WeightBasis k l η => productMinor P.val))

def projectedWeightRelation {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) :
    Submodule ℚ (↥(allowedWeight w k l η) → ℚ) :=
  (weightRelation k l η).map (restrictCoordinates (allowedWeight w k l η))

def projectedMultiplicity {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) : ℕ :=
  Module.finrank ℚ (projectedWeightRelation w k l η)

theorem projectedMultiplicity_mono {n : ℕ} (w : Equiv.Perm (Fin n))
    (k l : ℕ) (η : Fin n → ℕ) (i j : Fin n) (hij : i < j) (hη : η i < η j) :
    projectedMultiplicity w k l η ≤
      projectedMultiplicity w k l (η ∘ Equiv.swap i j) := by
  apply projectionRank_mono_switch
    (fun P : WeightBasis k l η => productMinor P.val)
    (fun P : WeightBasis k l (η ∘ Equiv.swap i j) => productMinor P.val)
    (allowedWeight w k l η) (allowedWeight w k l (η ∘ Equiv.swap i j))
    (weightBasisEquiv k l η i j) (fun P => pairUnit (Equiv.swap i j) P.val)
    (matrixRename (Equiv.swap i j)).toLinearEquiv
  · intro P
    exact productMinor_switch _ _
  · intro P hP
    exact weightBasis_switch_allowed hij hη hP

/-- Multigraded dimension of the algebra obtained from the full flag relation
kernel by setting individually forbidden Plücker variables to zero. -/
def geometricKeyCoefficient {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) : ℕ :=
  Module.finrank ℚ ((↥(allowedWeight w k l η) → ℚ) ⧸
    projectedWeightRelation w k l η)

def geometricMultiplicity {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) : ℕ :=
  (allowedWeight w k l η).card - geometricKeyCoefficient w k l η

theorem geometricMultiplicity_eq {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) :
    geometricMultiplicity w k l η = projectedMultiplicity w k l η := by
  unfold geometricMultiplicity geometricKeyCoefficient projectedMultiplicity
  have h := Submodule.finrank_quotient_add_finrank (projectedWeightRelation w k l η)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  omega

theorem geometricMultiplicity_mono {n : ℕ} (w : Equiv.Perm (Fin n))
    (k l : ℕ) (η : Fin n → ℕ) (i j : Fin n) (hij : i < j) (hη : η i < η j) :
    geometricMultiplicity w k l η ≤
      geometricMultiplicity w k l (η ∘ Equiv.swap i j) := by
  rw [geometricMultiplicity_eq, geometricMultiplicity_eq]
  exact projectedMultiplicity_mono w k l η i j hij hη

end
end CapeZemel

#print axioms CapeZemel.geometricMultiplicity_mono
