module
public import NPModel
@[expose] public section
namespace PureMulti
open Submodule Module
noncomputable section
universe u
variable {F:Type u} [Field F]

/-- The eight exceptional coordinate 3-spaces define an actual rank-three paving
q-matroid: boundedness, monotonicity and submodularity hold for every subspace. -/
theorem npQRank_valid : QMatroidConnectivity.QRank (npQRank (F:=F)) := by
  classical
  refine ⟨fun A => (npQRank_le A).1, ?_, ?_⟩
  · intro A B hAB
    by_cases hb : badSpace B
    · by_cases h : A=B
      · rw [h]
      · have hs : finrank F A < finrank F B := by
          have hle := Submodule.finrank_mono hAB
          by_contra! hn
          exact h (Submodule.eq_of_le_of_finrank_le hAB hn)
        have hbd := badSpace_dim hb
        have ha := (npQRank_le A).1
        have hbr : npQRank B=2 := by simp [npQRank,hb]
        omega
    · have hle := Submodule.finrank_mono hAB
      have ha := npQRank_le A
      unfold npQRank
      rw [ite_eq_right hb]
      change npQRank A ≤ _
      omega
  · intro A B
    by_cases hAB : A≤B
    · rw [sup_eq_right.mpr hAB,inf_eq_left.mpr hAB,Nat.add_comm]
    by_cases hBA : B≤A
    · rw [sup_eq_left.mpr hBA,inf_eq_right.mpr hBA]
    have hiA : finrank F ↥(A⊓B) < finrank F A := by
      by_contra! hn
      have he : A⊓B=A := Submodule.eq_of_le_of_finrank_le inf_le_left hn
      exact hAB (inf_eq_left.mp he)
    have hiB : finrank F ↥(A⊓B) < finrank F B := by
      by_contra! hn
      have he : A⊓B=B := Submodule.eq_of_le_of_finrank_le inf_le_right hn
      exact hBA (inf_eq_right.mp he)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hs := npQRank_le (A⊔B)
    have hi := npQRank_le (A⊓B)
    by_cases ha : badSpace A <;> by_cases hb : badSpace B
    · have hij := bad_inter_dim ha hb (fun h => hAB h.le)
      have har : npQRank A=2 := by simp [npQRank,ha]
      have hbr : npQRank B=2 := by simp [npQRank,hb]
      omega
    · have had := badSpace_dim ha
      have har : npQRank A=2 := by simp [npQRank,ha]
      have hbr : npQRank B=min (finrank F B) 3 := by simp [npQRank,hb]
      omega
    · have hbd := badSpace_dim hb
      have har : npQRank A=min (finrank F A) 3 := by simp [npQRank,ha]
      have hbr : npQRank B=2 := by simp [npQRank,hb]
      omega
    · have har : npQRank A=min (finrank F A) 3 := by simp [npQRank,ha]
      have hbr : npQRank B=min (finrank F B) 3 := by simp [npQRank,hb]
      omega

#print axioms npQRank_valid
end
end PureMulti
