module
public import FourierExists
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K G : Type*} [Field K] [AddCommGroup G] [Fintype G] [DecidableEq G]
set_option linter.unusedSectionVars false

theorem chars_independent :
    LinearIndependent K (fun χ : AddChar G K => (χ : G→K)) := by
  exact (linearIndependent_monoidHom (Multiplicative G) K).comp
    AddChar.toMonoidHomEquiv AddChar.toMonoidHomEquiv.injective

noncomputable instance charFintype : Fintype (AddChar G K) :=
  @Fintype.ofFinite _ (chars_independent (K:=K) (G:=G)).finite

instance charNonempty : Nonempty (AddChar G K) :=
  ⟨{toFun := fun _ => 1, map_zero_eq_one' := rfl, map_add_eq_mul' := by simp}⟩

variable [IsAlgClosed K]
def charBasis (hcard : (Fintype.card G:K) ≠ 0) :
    Basis (AddChar G K) K (G→K) :=
  Basis.mk (chars_independent (K:=K) (G:=G)) (by
    rw [show span K (range (fun χ : AddChar G K => (χ:G→K))) = ⊤ from charSpan_top hcard])

@[simp] theorem charBasis_apply (hcard : (Fintype.card G:K) ≠ 0) (χ:AddChar G K) :
    charBasis hcard χ = χ := by simp [charBasis]

theorem evaluation_independent (hcard : (Fintype.card G:K) ≠ 0) :
    LinearIndependent K (fun g : G => fun χ : AddChar G K => χ g) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc g
  let L : (G→K)→ₗ[K] K := ∑ a:G,c a • LinearMap.proj a
  have hL : ∀ f:G→K, L f = ∑ a,c a*f a := by
    intro f
    simp [L,LinearMap.sum_apply,smul_eq_mul]
  have hker : charSpan (K:=K) (G:=G) ≤ L.ker := by
    apply span_le.mpr
    rintro _ ⟨χ,rfl⟩
    change L (fun g => χ g) = 0
    rw [hL]
    have H := congrFun hc χ
    simpa [smul_eq_mul] using H
  rw [charSpan_top hcard] at hker
  have H : L (Pi.single g 1) = 0 := LinearMap.mem_ker.mp (hker (show Pi.single g 1 ∈ (⊤ : Submodule K (G→K)) from trivial))
  rw [hL] at H
  rw [Finset.sum_eq_single g] at H
  · simpa using H
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem cardinal_char (hcard : (Fintype.card G:K) ≠ 0) :
    Fintype.card (AddChar G K) = Fintype.card G := by
  rw [← finrank_eq_card_basis (charBasis hcard), Module.finrank_fintype_fun_eq_card]

def actualFourierBasis (hcard : (Fintype.card G:K) ≠ 0) :
    Basis G K (AddChar G K→K) :=
  basisOfLinearIndependentOfCardEqFinrank (evaluation_independent hcard) (by
    rw [Module.finrank_fintype_fun_eq_card,cardinal_char hcard])

@[simp] theorem actualFourierBasis_apply (hcard : (Fintype.card G:K) ≠ 0)
    (g:G) (χ:AddChar G K) : actualFourierBasis hcard g χ = χ g := by
  simp [actualFourierBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

theorem actualFourierBasis_isFourier (hcard : (Fintype.card G:K) ≠ 0) :
    FourierBasis (actualFourierBasis hcard) := by
  constructor
  · ext χ
    simp
  · intro g h
    ext χ
    simp [AddChar.map_add_eq_mul]

#print axioms actualFourierBasis_isFourier
end DeterminantalKneser
