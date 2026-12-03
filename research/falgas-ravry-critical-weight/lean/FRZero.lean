import FRPaper

namespace FalgasRavry
open Finset Filter
open scoped Topology

/-- Every nonempty initial segment of the ordered n-element ground set. -/
def chainRow {n:ℕ} (i:Fin n) : Finset (Fin n) := univ.filter (fun j => j ≤ i)

def chain (n:ℕ) : Family (Fin n) := univ.image chainRow

lemma chain_inj (n:ℕ) : Function.Injective (@chainRow n) := by
  intro i j h
  apply le_antisymm
  · have hI : i∈chainRow i := by simp [chainRow]
    rw [h] at hI
    simpa [chainRow] using hI
  · have hJ : j∈chainRow j := by simp [chainRow]
    rw [←h] at hJ
    simpa [chainRow] using hJ

lemma chain_card (n:ℕ) : (chain n).card=n := by
  simp [chain,Finset.card_image_of_injective _ (chain_inj n)]

lemma chain_closed (n:ℕ) : UnionClosed (chain n) := by
  intro A hA B hB
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
  refine Finset.mem_image.mpr ⟨max i j,Finset.mem_univ _,?_⟩
  ext x
  simp [chainRow,le_max_iff]

lemma chain_separates (n:ℕ) : Separating (chain n) := by
  intro i j he
  rcases lt_or_gt_of_ne he with h | h
  · refine ⟨chainRow i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,Or.inl ⟨?_,?_⟩⟩ <;> simp [chainRow,not_le.mpr h]
  · refine ⟨chainRow j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,Or.inr ⟨?_,?_⟩⟩ <;> simp [chainRow,not_le.mpr h]

/-- If degree zero is read into the first sentence of the printed C4,
take n=m, c=1, and multiplicative scale error u=1. Then even its three-quarter
version fails for all positive m. This is distinct from the true l≥1 theorem. -/
theorem literal_zero_order_false (m:ℕ) (hm:0<m) :
   let F := chain m
   F.card=m ∧ UnionClosed F ∧ Separating F ∧ (m:ℝ)=criticalScale 0 m ∧
     (weight 0 F:ℝ) < (3/4:ℝ)*statedLeading 0 m 1 := by
  refine ⟨chain_card m,chain_closed m,chain_separates m,?_,?_⟩
  · simp [criticalScale]
  · have hw : weight 0 (chain m)=m := by simp [weight,chain_card]
    rw [hw]
    change (m:ℝ) < (3/4:ℝ)*((m:ℝ)*(logTwo m)^0*(1/((1:ℝ)*2^0)+(1:ℝ)^1/1))
    have hp : 0<(m:ℝ) := by exact_mod_cast hm
    norm_num
    linarith
#print axioms literal_zero_order_false
end FalgasRavry
