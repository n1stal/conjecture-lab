module
public import CBLInfinite
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section
namespace CBL

/-- Bateman–Erdős P_j: more than j allowed parts remain in the original set,
and the gcd after deleting any j distinct members is 1. -/
def PropertyP (A:Set ℕ) (j:ℕ) : Prop :=
  (∃ T:Finset ℕ, (↑T:Set ℕ)⊆A ∧ T.card=j+1) ∧
  ∀ S:Finset ℕ, (↑S:Set ℕ)⊆A → S.card=j →
    ∀ d:ℕ, (∀ a∈A,a∉S → d∣a) → d=1

lemma allProperties_P {A:Set ℕ} (h:AllProperties A) (j:ℕ) : PropertyP A j := by
  refine ⟨h.1.exists_subset_card_eq (j+1),?_⟩
  intro S _ _ d hd
  exact h.2 S d hd

/-- Exact ratio for k=0 in Castaño-Bernard–Luca Conjecture 1, using p(-1)=0. -/
noncomputable def rhoZero (A:Set ℕ) (n:ℕ) : ℚ :=
  let p : ℚ := restrictedCount A n
  let prev : ℚ := if n=0 then 0 else restrictedCount A (n-1)
  (p-prev)/p

theorem rhoZero_decrease_iff (A:Set ℕ) (n:ℕ) (hn:0<n) :
    rhoZero A (n+1)<rhoZero A n ↔
      restrictedCount A (n-1)*restrictedCount A (n+1)<(restrictedCount A n)^2 := by
  simp only [rhoZero,show n+1≠0 by omega,show n≠0 by omega,ite_false,Nat.add_sub_cancel]
  have hnq : (0:ℚ)<(restrictedCount A n:ℚ) := by exact_mod_cast restricted_pos A n
  have hsq : (0:ℚ)<(restrictedCount A (n+1):ℚ) := by exact_mod_cast restricted_pos A (n+1)
  rw [div_lt_div_iff₀ hsq hnq]
  have he :
      ((restrictedCount A (n+1):ℚ)-(restrictedCount A n:ℚ))*(restrictedCount A n:ℚ) <
        ((restrictedCount A n:ℚ)-(restrictedCount A (n-1):ℚ))*(restrictedCount A (n+1):ℚ) ↔
      (restrictedCount A (n-1):ℚ)*(restrictedCount A (n+1):ℚ)<(restrictedCount A n:ℚ)^2 := by
    constructor <;> intro h <;> linarith
  rw [he]
  exact_mod_cast (Iff.rfl :
      restrictedCount A (n-1)*restrictedCount A (n+1)<(restrictedCount A n)^2 ↔
      restrictedCount A (n-1)*restrictedCount A (n+1)<(restrictedCount A n)^2)

/-- Counterexample in the exact k=0 ratio language of the published conjecture. -/
theorem ratio_counterexample (h:ExtensionExists) :
    ∃ A:Set ℕ, 1∈A ∧ (∀ a∈A,0<a) ∧ (∀ j:ℕ,PropertyP A (j+1)) ∧
      ¬∃ N:ℕ, ∀ n≥N, rhoZero A (n+1)<rhoZero A n := by
  obtain ⟨A,h1,hpos,hP,hLC⟩:=infinite_counterexample h
  refine ⟨A,h1,hpos,fun j=>allProperties_P hP (j+1),?_⟩
  rintro ⟨N,hN⟩
  apply hLC
  refine ⟨N,?_⟩
  intro n hn
  exact ((rhoZero_decrease_iff A n (by omega)).mp (hN n (by omega))).le

#print axioms ratio_counterexample
end CBL
