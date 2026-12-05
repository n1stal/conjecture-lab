module
public import BE1974OrdinaryMertensUpper
public import BE1974OrdinaryBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 600000

/-- Elementary symmetric sums in the reciprocals of the actual primes. -/
noncomputable def elemWeight (P : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard r, ∏ p ∈ S, (p:ℝ)⁻¹

theorem elemWeight_nonneg (P : Finset ℕ) (r : ℕ) : 0 ≤ elemWeight P r := by
  unfold elemWeight
  exact Finset.sum_nonneg (fun S _ => Finset.prod_nonneg (fun p _ => by positivity))

theorem elemWeight_mono {P Q : Finset ℕ} (h : P ⊆ Q) (r : ℕ) :
    elemWeight P r ≤ elemWeight Q r := by
  unfold elemWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hS).1.trans h,
      (mem_powersetCard.mp hS).2⟩
  · intro S _ _
    exact Finset.prod_nonneg (fun _ _ => by positivity)

/-- Marking a point of an (r+1)-set is equivalent to adjoining that point
to the remaining r-set. -/
theorem elemWeight_recurrence (P : Finset ℕ) (r : ℕ) :
    ((r+1:ℕ):ℝ) * elemWeight P (r+1) =
      ∑ S ∈ P.powersetCard r, (∏ p∈S,(p:ℝ)⁻¹)*harmMass (P\S) := by
  classical
  let f : Finset ℕ → ℝ := fun S => ∏ p∈S,(p:ℝ)⁻¹
  calc
    _ = ∑ S ∈ P.powersetCard (r+1), ∑ p∈S, f S := by
      unfold elemWeight
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      simp only [Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2, f]
    _ = ∑ S ∈ P.powersetCard r, ∑ p∈P\S, f S * (p:ℝ)⁻¹ := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun a _ => ⟨a.1.erase a.2,a.2⟩)
        (fun a _ => ⟨insert a.2 a.1,a.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        have h := Finset.mem_sigma.mp ha
        have hS := Finset.mem_powersetCard.mp h.1
        apply Finset.mem_sigma.mpr
        constructor
        · apply Finset.mem_powersetCard.mpr
          refine ⟨(Finset.erase_subset _ _).trans hS.1,?_⟩
          rw [Finset.card_erase_of_mem h.2,hS.2]
          omega
        · exact Finset.mem_sdiff.mpr ⟨hS.1 h.2,Finset.notMem_erase _ _⟩
      · intro a ha
        have h := Finset.mem_sigma.mp ha
        have hS := Finset.mem_powersetCard.mp h.1
        have hp := Finset.mem_sdiff.mp h.2
        apply Finset.mem_sigma.mpr
        constructor
        · exact Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hp.1 hS.1,by rw [Finset.card_insert_of_notMem hp.2,hS.2]⟩
        · exact Finset.mem_insert_self _ _
      · intro a ha
        have h := Finset.mem_sigma.mp ha
        rcases a with ⟨S,p⟩
        simp only [Finset.insert_erase h.2]
      · intro a ha
        have h := Finset.mem_sigma.mp ha
        rcases a with ⟨S,p⟩
        simp only [Finset.erase_insert (Finset.mem_sdiff.mp h.2).2]
      · intro a ha
        have h := Finset.mem_sigma.mp ha
        change f a.1 = f (a.1.erase a.2)*(a.2:ℝ)⁻¹
        unfold f
        have he:=Finset.prod_insert (f:=fun p : ℕ=>(p:ℝ)⁻¹) (Finset.notMem_erase a.2 a.1)
        rw [Finset.insert_erase h.2] at he
        exact he.trans (mul_comm _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      simp only [harmMass,Finset.mul_sum,f]

theorem elemWeight_succ_upper (P : Finset ℕ) (r : ℕ) :
    ((r+1:ℕ):ℝ)*elemWeight P (r+1) ≤ harmMass P*elemWeight P r := by
  rw [elemWeight_recurrence,elemWeight,Finset.mul_sum]
  refine Finset.sum_le_sum (fun S _ => ?_)
  rw [mul_comm (harmMass P)]
  apply mul_le_mul_of_nonneg_left
  · unfold harmMass
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => by positivity)
  · exact Finset.prod_nonneg (fun _ _ => by positivity)

theorem elemWeight_succ_lower {P : Finset ℕ} {T : ℕ} (hT : 0<T)
    (hP : ∀p∈P,T<p) (r : ℕ) :
    (harmMass P-(r:ℝ)/(T:ℝ))*elemWeight P r ≤
      ((r+1:ℕ):ℝ)*elemWeight P (r+1) := by
  rw [elemWeight_recurrence,elemWeight,Finset.mul_sum]
  refine Finset.sum_le_sum (fun S hS => ?_)
  have hs := Finset.mem_powersetCard.mp hS
  rw [mul_comm (harmMass P-(r:ℝ)/(T:ℝ))]
  apply mul_le_mul_of_nonneg_left
  · have he : harmMass (P\S)+harmMass S=harmMass P := by
      unfold harmMass
      exact Finset.sum_sdiff hs.1
    have hb : harmMass S≤(r:ℝ)/(T:ℝ) := by
      unfold harmMass
      calc
        _ ≤ ∑p∈S,(T:ℝ)⁻¹ := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact inv_anti₀ (by exact_mod_cast hT) (by exact_mod_cast (hP p (hs.1 hp)).le)
        _ = _ := by simp [hs.2,div_eq_mul_inv]
    linarith
  · exact Finset.prod_nonneg (fun _ _=> by positivity)

theorem elemWeight_include {P : Finset ℕ} {p : ℕ} (hp:p∈P) (r:ℕ) :
    (∑ S ∈ (P.powersetCard (r+1)).filter (fun S=>p∈S), ∏ a∈S,(a:ℝ)⁻¹) =
      (p:ℝ)⁻¹ * elemWeight (P.erase p) r := by
  classical
  rw [elemWeight,Finset.mul_sum]
  refine Finset.sum_bij' (fun S _=>S.erase p) (fun S _=>insert p S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hs := Finset.mem_filter.mp hS
    have h := Finset.mem_powersetCard.mp hs.1
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,h.1 (Finset.mem_erase.mp hx).2⟩
    · rw [Finset.card_erase_of_mem hs.2,h.2]
      omega
  · intro S hS
    have h := Finset.mem_powersetCard.mp hS
    have hn : p∉S := fun hh=>Finset.notMem_erase _ _ (h.1 hh)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hp (h.1.trans (Finset.erase_subset _ _)),
       by rw [Finset.card_insert_of_notMem hn,h.2]⟩,Finset.mem_insert_self _ _⟩
  · intro S hS
    exact Finset.insert_erase (Finset.mem_filter.mp hS).2
  · intro S hS
    exact Finset.erase_insert (fun hh=>Finset.notMem_erase _ _
      ((Finset.mem_powersetCard.mp hS).1 hh))
  · intro S hS
    have he:=Finset.prod_insert (f:=fun p : ℕ=>(p:ℝ)⁻¹) (Finset.notMem_erase p S)
    rw [Finset.insert_erase (Finset.mem_filter.mp hS).2] at he
    exact he

#print axioms elemWeight_recurrence
#print axioms elemWeight_succ_upper
#print axioms elemWeight_succ_lower
#print axioms elemWeight_include

end ESS1967
