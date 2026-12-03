module
public import SaturatingNormal
public import ContactNormal

@[expose] public section
open Matrix Finset Filter Complex
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
variable {m n : ℕ}
local notation "A" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ

theorem contact_pure_or_transpose_hole (hd : 1<((m*n:ℕ):ℝ))
    {X : ℕ → A} {X0 : A} (hx : Tendsto X atTop (𝓝 X0))
    (hp : purity X0 = (((m*n:ℕ):ℝ)-1)⁻¹)
    (h : ∀ i, PPTEntangled (X i)) :
    ∃ q : Fin m×Fin n→ℂ, (∑ p, normSq (q p))=1 ∧
      (X0=(((m*n:ℕ):ℝ)-1)⁻¹ • (1-dyad q q) ∨
       X0=(((m*n:ℕ):ℝ)-1)⁻¹ • (1-HildebrandPhysical.pt (dyad q q))) := by
  obtain ⟨hH,hT,hB,hP,-⟩:=contact_unique_normal hd hx hp h
  obtain ⟨q,hq,hr⟩:=physical_saturating_normal hH hT hB hP
  have hN : ((m*n:ℕ):ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hd)
  have hf : (((m*n:ℕ):ℝ)-1)⁻¹ • (1-mirror X0)=X0 := by
    simp only [mirror,sub_sub_cancel,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      smul_smul] at *
    rw [inv_mul_cancel₀ hN,one_smul]
  exact ⟨q,hq,hr.elim (fun hh => Or.inl (hf.symm.trans (by rw [hh])))
    (fun hh => Or.inr (hf.symm.trans (by rw [hh])))⟩

#print axioms contact_pure_or_transpose_hole
end
end PPTBoundary
