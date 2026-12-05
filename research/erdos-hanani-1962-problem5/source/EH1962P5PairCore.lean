module
public import EH1962P5Schedule

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Labels whose first time has arrived. -/
def firstLabels (n : ℕ) : Finset ℕ :=
  (Finset.range (Nat.sqrt n+1)).filter PairLabel

/-- Labels whose second time has arrived. -/
def doneLabels (n : ℕ) : Finset ℕ := firstLabels (n-1)

theorem mem_firstLabels (j n : ℕ) : j∈firstLabels n ↔ PairLabel j ∧ j*j≤n :=
  label_mem_first_iff j n

theorem mem_doneLabels (j n : ℕ) : j∈doneLabels n ↔ PairLabel j ∧ j*j+1≤n := by
  rw [doneLabels,mem_firstLabels]
  constructor
  · rintro ⟨hj,h⟩
    have h4 := pairLabel_ge_four hj
    have hp : 0<j*j := Nat.mul_pos (by omega) (by omega)
    exact ⟨hj,by omega⟩
  · rintro ⟨hj,h⟩
    exact ⟨hj,by omega⟩

def firstPart (ε : ℕ→ℝ) (n : ℕ) : ℝ :=
  if PairLabel (Nat.sqrt n) ∧ n = Nat.sqrt n * Nat.sqrt n
  then ε n * (Nat.sqrt n : ℝ) else 0

def secondPart (δ ε : ℕ→ℝ) (n : ℕ) : ℝ :=
  if PairLabel (Nat.sqrt n) ∧ n = Nat.sqrt n * Nat.sqrt n + 1
  then ε n * ((Nat.sqrt n : ℝ)+δ (Nat.sqrt n)) else 0

theorem signed_pair_term (δ ε : ℕ→ℝ) (n : ℕ) :
    ε n * pairSeries δ n = firstPart ε n + secondPart δ ε n := by
  by_cases hL : PairLabel (Nat.sqrt n)
  · by_cases h₁ : n = Nat.sqrt n * Nat.sqrt n
    · have h₂ : n ≠ Nat.sqrt n * Nat.sqrt n + 1 := by omega
      have hF : PairLabel (Nat.sqrt n) ∧ n = Nat.sqrt n * Nat.sqrt n := ⟨hL,h₁⟩
      have hS : ¬(PairLabel (Nat.sqrt n) ∧ n = Nat.sqrt n * Nat.sqrt n+1) :=
        fun h => h₂ h.2
      simp only [pairSeries,firstPart,secondPart,ite_eq_left hL,ite_eq_left h₁,
        ite_eq_left hF,ite_eq_right hS,add_zero]
    · by_cases h₂ : n = Nat.sqrt n * Nat.sqrt n+1
      · have hF : ¬(PairLabel (Nat.sqrt n) ∧ n = Nat.sqrt n * Nat.sqrt n) :=
          fun h => h₁ h.2
        have hS : PairLabel (Nat.sqrt n) ∧ n = Nat.sqrt n * Nat.sqrt n+1 := ⟨hL,h₂⟩
        simp only [pairSeries,firstPart,secondPart,ite_eq_left hL,ite_eq_right h₁,ite_eq_left h₂,
          ite_eq_right hF,ite_eq_left hS,zero_add]
      · simp [pairSeries,firstPart,secondPart,hL,h₁,h₂]
  · simp [pairSeries,firstPart,secondPart,hL]

theorem firstPart_sum (ε : ℕ→ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, firstPart ε k) =
      ∑ j ∈ firstLabels n, ε (j*j) * (j:ℝ) := by
  unfold firstPart
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => j*j) ?_ ?_ ?_ ?_
  · intro j hj
    have h := (mem_firstLabels j n).mp hj
    have h4 := pairLabel_ge_four h.1
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.sqrt_eq]
    have hp : 0<j*j := Nat.mul_pos (by omega) (by omega)
    exact ⟨⟨by omega,h.2⟩,h.1,True.intro⟩
  · intro j hj l hl he
    have hs := congrArg Nat.sqrt he
    simpa only [Nat.sqrt_eq] using hs
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_Icc] at hk
    refine ⟨Nat.sqrt k,(mem_firstLabels _ _).mpr ⟨hk.2.1,?_⟩,hk.2.2.symm⟩
    rw [← hk.2.2]
    exact hk.1.2
  · intro j hj
    simp only [Nat.sqrt_eq]

theorem secondPart_sum (δ ε : ℕ→ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, secondPart δ ε k) =
      ∑ j ∈ doneLabels n, ε (j*j+1) * ((j:ℝ)+δ j) := by
  unfold secondPart
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => j*j+1) ?_ ?_ ?_ ?_
  · intro j hj
    have h := (mem_doneLabels j n).mp hj
    have h4 := pairLabel_ge_four h.1
    have hs : Nat.sqrt (j*j+1)=j := Nat.sqrt_add_eq j (by omega)
    simp only [Finset.mem_filter,Finset.mem_Icc,hs]
    exact ⟨⟨by omega,h.2⟩,h.1,True.intro⟩
  · intro j hj l hl he
    have he' : j*j=l*l := by omega
    have hs := congrArg Nat.sqrt he'
    simpa only [Nat.sqrt_eq] using hs
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_Icc] at hk
    refine ⟨Nat.sqrt k,(mem_doneLabels _ _).mpr ⟨hk.2.1,?_⟩,hk.2.2.symm⟩
    rw [← hk.2.2]
    exact hk.1.2
  · intro j hj
    have h := (mem_doneLabels j n).mp hj
    have h4 := pairLabel_ge_four h.1
    rw [Nat.sqrt_add_eq j (by omega : 1≤j+j)]

/-- Accumulated net contributions from completed pairs. -/
def completedBaseline (δ ε : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ doneLabels n, (ε (j*j) * (j:ℝ) + ε (j*j+1)*((j:ℝ)+δ j))

theorem partialSum_pair_decomp (δ ε : ℕ→ℝ) {n : ℕ} (hn : 1≤n) :
    partialSum (pairSeries δ) ε n = completedBaseline δ ε n + firstPart ε n := by
  have hS : insert n (Finset.Icc 1 (n-1)) = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  have hnot : n∉Finset.Icc 1 (n-1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum : (∑ k ∈ Finset.Icc 1 n, firstPart ε k) =
      (∑ k ∈ Finset.Icc 1 (n-1), firstPart ε k)+firstPart ε n := by
    rw [← hS,Finset.sum_insert hnot,add_comm]
  unfold partialSum
  calc
    _ = ∑ k ∈ Finset.Icc 1 n, (firstPart ε k+secondPart δ ε k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact signed_pair_term δ ε k
    _ = _ := by
      rw [Finset.sum_add_distrib,hsum,firstPart_sum ε (n-1),secondPart_sum]
      unfold completedBaseline doneLabels
      rw [Finset.sum_add_distrib]
      ring

def baselineMean (δ ε : ℕ→ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, completedBaseline δ ε k)/(n:ℝ)

def excursionMean (ε : ℕ→ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ firstLabels n, ε (j*j)*(j:ℝ))/(n:ℝ)

theorem cesaro_pair_decomp (δ ε : ℕ→ℝ) (n : ℕ) :
    cesaro (pairSeries δ) ε n = baselineMean δ ε n + excursionMean ε n := by
  unfold cesaro baselineMean excursionMean
  have hsum : (∑ k ∈ Finset.Icc 1 n, partialSum (pairSeries δ) ε k) =
      ∑ k ∈ Finset.Icc 1 n, (completedBaseline δ ε k+firstPart ε k) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact partialSum_pair_decomp δ ε (Finset.mem_Icc.mp hk).1
  rw [hsum,Finset.sum_add_distrib,firstPart_sum,add_div]

end ErdosHanani1962
