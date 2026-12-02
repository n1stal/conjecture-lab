module
public import BatchDiagonal
public import BatchAsymptotic
public import DirectDiagonal
@[expose] public section
open scoped BigOperators Topology
open Filter Set
namespace QuantumGate
noncomputable section

def naiveBudget (n r : ℕ) : ℕ :=
  (n+1)*(16*Fintype.card (Fin r × Fin n)*Fintype.card ((Fin r × Fin n)→Bool))

theorem naive_prep (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) (r : ℕ) :
    prepCopies n ψ r (naiveBudget n r) :=
  prepCopies_from_diagonal (DirectDiagonal.direct_diagBound r n) ψ h

def remainderBudget (n D : ℕ) : ℕ := ∑ r ∈ Finset.range D, naiveBudget n r

theorem remainder_prep (n D : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1)
    (r : ℕ) (hr : r < D) : prepCopies n ψ r (remainderBudget n D) :=
  prepCopies_mono (naive_prep n ψ h r) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr))

def batchBudget (n : ℕ) : ℕ := (n+1)*(284*2^n*(n+1)^3)

theorem full_batch_prep (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) :
    prepCopies n ψ (2^n) (batchBudget n) :=
  prepCopies_from_diagonal (MassProduction.diagonal_bound n) ψ h

theorem mass_production_all (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) (r : ℕ) :
    prepCopies n ψ r ((r/2^n)*batchBudget n + remainderBudget n (2^n)) :=
  prepCopies_all (Nat.two_pow_pos n) (full_batch_prep n ψ h) (remainder_prep n (2^n) ψ h) r

theorem ratio_batchBudget (n : ℕ) :
    (batchBudget n : ℝ) / ((2^n : ℕ) : ℝ) = 284*(n+1 : ℝ)^4 := by
  unfold batchBudget
  push_cast
  field_simp

theorem polynomial_amortized_exact_state (n : ℕ) (ψ : StateFactor.State n)
    (h : ∑ x, ‖ψ x‖^2=1) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ r ≥ N, ∃ c : ℕ,
      prepCopies n ψ r c ∧ (c:ℝ)/r ≤ 284*(n+1 : ℝ)^4 + ε := by
  have hh := prepCopies_amortized (Nat.two_pow_pos n) (full_batch_prep n ψ h) (remainder_prep n (2^n) ψ h)
  rw [ratio_batchBudget] at hh
  exact hh

def minCost (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) (r : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ c, prepCopies n ψ r c from ⟨_,naive_prep n ψ h r⟩)

theorem minCost_spec (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) (r : ℕ) :
    prepCopies n ψ r (minCost n ψ h r) := by
  classical
  exact Nat.find_spec (show ∃ c, prepCopies n ψ r c from ⟨_,naive_prep n ψ h r⟩)

theorem minCost_le (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1)
    (r c : ℕ) (hp : prepCopies n ψ r c) : minCost n ψ h r ≤ c := by
  classical
  exact Nat.find_min' (show ∃ c, prepCopies n ψ r c from ⟨_,naive_prep n ψ h r⟩) hp

def ratioSet (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) : Set ℝ :=
  (fun r : ℕ => (minCost n ψ h r : ℝ)/r) '' {r : ℕ | 0<r}

theorem ratioSet_nonempty (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) :
    (ratioSet n ψ h).Nonempty := ⟨_,1,by norm_num,rfl⟩

theorem ratioSet_bddBelow (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) :
    BddBelow (ratioSet n ψ h) := by
  refine ⟨0,?_⟩
  rintro y ⟨r,hr,rfl⟩
  positivity

theorem minCost_limit (n : ℕ) (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) :
    Tendsto (fun r : ℕ => (minCost n ψ h r : ℝ)/r) atTop (𝓝 (sInf (ratioSet n ψ h))) := by
  let L := sInf (ratioSet n ψ h)
  have hlower (r : ℕ) (hr : 0<r) : L ≤ (minCost n ψ h r : ℝ)/r :=
    csInf_le (ratioSet_bddBelow n ψ h) ⟨r,hr,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
    exact ha.trans_le (hlower r (by omega))
  · intro a ha
    have hmid : L < (a+L)/2 := by linarith
    obtain ⟨v,⟨D,hD,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (ratioSet_nonempty n ψ h) hmid
    let ε : ℝ := (a-L)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨N,hN⟩ := prepCopies_amortized hD (minCost_spec n ψ h D)
      (remainder_prep n D ψ h) ε hε
    filter_upwards [eventually_ge_atTop N] with r hr
    obtain ⟨c,hc,hcr⟩ := hN r hr
    have hm : (minCost n ψ h r : ℝ)/r ≤ (c:ℝ)/r := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast minCost_le n ψ h r c hc
    dsimp [ε] at hcr
    linarith

theorem minCost_limit_polynomial (n : ℕ) (ψ : StateFactor.State n)
    (h : ∑ x, ‖ψ x‖^2=1) :
    ∃ L : ℝ, 0≤L ∧ L≤284*(n+1 : ℝ)^4 ∧
      Tendsto (fun r : ℕ => (minCost n ψ h r : ℝ)/r) atTop (𝓝 L) := by
  refine ⟨sInf (ratioSet n ψ h),?_,?_,minCost_limit n ψ h⟩
  · apply le_csInf (ratioSet_nonempty n ψ h)
    rintro v ⟨r,hr,rfl⟩
    positivity
  · calc
      _ ≤ (minCost n ψ h (2^n) : ℝ)/((2^n:ℕ):ℝ) := csInf_le (ratioSet_bddBelow n ψ h) ⟨2^n,Nat.two_pow_pos n,rfl⟩
      _ ≤ (batchBudget n : ℝ)/((2^n:ℕ):ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast minCost_le n ψ h (2^n) (batchBudget n) (full_batch_prep n ψ h)
      _ = _ := ratio_batchBudget n

#print axioms mass_production_all
#print axioms polynomial_amortized_exact_state
#print axioms minCost_limit_polynomial
end
end QuantumGate
