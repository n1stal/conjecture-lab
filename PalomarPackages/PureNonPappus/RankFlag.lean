module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace QMatroidConnectivity
noncomputable section
open Module
variable {F V:Type*} [hF : Field F] [hA : AddCommGroup V] [hM : Module F V] [hD : FiniteDimensional F V]
abbrev dim (A:Submodule F V) : ℕ := Module.finrank F A
structure QRank (r:Submodule F V→ℕ) : Prop where
  bounded : ∀ A, r A ≤ dim A
  monotone : Monotone r
  submodular : ∀A B,r (A ⊔ B)+r (A ⊓ B) ≤ r A+r B

def QIndependent (r:Submodule F V→ℕ)(A:Submodule F V) : Prop := r A=dim A
def QCircuit (r:Submodule F V→ℕ)(C:Submodule F V) : Prop := r C<dim C ∧ ∀ A<C,QIndependent r A
def rel (r:Submodule F V→ℕ)(x y:{A:Submodule F V // dim A=1}) : Prop := x=y ∨ ∃ C,QCircuit r C ∧ x.val≤C ∧ y.val≤C

def gap (A S:Submodule F V) : ℕ := dim A-dim (A⊓S)
def flagRank (L H:Submodule F V)(A:Submodule F V) : ℕ := min (gap A L) (1+gap A H)

theorem gap_cast (A S:Submodule F V) : (gap A S:ℤ)=(dim A:ℤ)-dim (A⊓S) := by
  unfold gap
  rw [Nat.cast_sub (Submodule.finrank_mono inf_le_left)]

theorem gap_eq_sup (A S:Submodule F V) : gap A S = dim (A⊔S)-dim S := by
  have h:=Submodule.finrank_sup_add_finrank_inf_eq A S
  unfold gap dim at *
  omega

theorem gap_mono (S:Submodule F V) : Monotone (fun A:Submodule F V=>gap A S) := by
  intro A B hAB
  change gap A S≤gap B S
  rw [gap_eq_sup,gap_eq_sup]
  exact Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_right hAB _)) _

theorem gap_mixed (A B S T:Submodule F V)(hST:S≤T) :
    gap (A⊓B) S+gap (A⊔B) T≤gap A S+gap B T := by
  have he : (A⊓S)⊓(B⊓T)=(A⊓B)⊓S := by
    apply le_antisymm <;> intro x hx
    · exact ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩
    · exact ⟨⟨hx.1.1,hx.2⟩,⟨hx.1.2,hST hx.2⟩⟩
  have hs : (A⊓S)⊔(B⊓T)≤(A⊔B)⊓T := by
    apply sup_le
    · exact le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans hST)
    · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right
  have hm:=Submodule.finrank_mono hs
  have h1:=Submodule.finrank_sup_add_finrank_inf_eq (A⊓S) (B⊓T)
  have h2:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [he] at h1
  have hA:=Submodule.finrank_mono (inf_le_left : A⊓S≤A)
  have hB:=Submodule.finrank_mono (inf_le_left : B⊓T≤B)
  have hC:=Submodule.finrank_mono (inf_le_left : (A⊓B)⊓S≤A⊓B)
  have hD:=Submodule.finrank_mono (inf_le_left : (A⊔B)⊓T≤A⊔B)
  unfold gap dim at *
  omega

theorem flagRank_qrank (L H:Submodule F V)(hLH:L≤H) : QRank (flagRank L H) := by
  constructor
  · intro A; exact (min_le_left _ _).trans (Nat.sub_le _ _)
  · intro A B hAB
    exact min_le_min (gap_mono L hAB) (Nat.add_le_add_left (gap_mono H hAB) 1)
  · intro A B
    unfold flagRank
    by_cases hA:gap A L≤1+gap A H
    · rw [min_eq_left hA]
      by_cases hB:gap B L≤1+gap B H
      · rw [min_eq_left hB]
        exact (Nat.add_le_add (min_le_left _ _) (min_le_left _ _)).trans (by simpa [add_comm] using gap_mixed A B L L le_rfl)
      · rw [min_eq_right (by omega : 1+gap B H≤gap B L)]
        have h:=gap_mixed A B L H hLH
        have h1:=min_le_left (gap (A⊓B) L) (1+gap (A⊓B) H)
        have h2:=min_le_right (gap (A⊔B) L) (1+gap (A⊔B) H)
        omega
    · rw [min_eq_right (by omega : 1+gap A H≤gap A L)]
      by_cases hB:gap B L≤1+gap B H
      · rw [min_eq_left hB]
        have h:=gap_mixed B A L H hLH
        rw [inf_comm B A,sup_comm B A] at h
        have h1:=min_le_left (gap (A⊓B) L) (1+gap (A⊓B) H)
        have h2:=min_le_right (gap (A⊔B) L) (1+gap (A⊔B) H)
        omega
      · rw [min_eq_right (by omega : 1+gap B H≤gap B L)]
        have h:=gap_mixed A B H H le_rfl
        have h1:=min_le_right (gap (A⊓B) L) (1+gap (A⊓B) H)
        have h2:=min_le_right (gap (A⊔B) L) (1+gap (A⊔B) H)
        omega

#print axioms flagRank_qrank
end
end QMatroidConnectivity
