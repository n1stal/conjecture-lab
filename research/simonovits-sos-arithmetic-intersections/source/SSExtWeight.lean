module
public import SSExtTail
public import SSExtResidues
@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- Uniform finite little-o for all feasible steps and residues. The
factorial modulus K is fixed first, and does not grow with n. -/
theorem all_step_weight (M H Q : ℕ) (hM:1≤M) (hH:1≤H) (hQ:1≤Q) :
    ∃ K≥1, ∃ N, ∀ n≥N, ∀ E : Finset ℕ,
    E⊆Icc (n.sqrt/M) (2*(n.sqrt/M)) → n.sqrt/M≤2*E.card →
    Q*(∑ d∈allowedSteps n E,
      min (d/Nat.gcd d K) (n/(n.sqrt/M))*ticketWeight n H d)≤n := by
  obtain ⟨A,N₁,hA,hhi⟩:=large_step_tail M H (2*Q) hM hH (by omega)
  obtain ⟨K,hK,N₂,hlo⟩:=GcdDensity.low_residues A H (2*Q) hA hH (by omega)
  refine ⟨K,hK,max N₁ N₂,?_⟩
  intro n hn E hED hE
  classical
  let T:=allowedSteps n E
  let d0:=A*(n.sqrt+1)
  let B:=T.filter fun d=>d0<d
  let w (d:ℕ):=min (d/Nat.gcd d K) (n/(n.sqrt/M))*ticketWeight n H d
  have hBT:B⊆T:=Finset.filter_subset _ _
  have hmid : T\B ⊆ Icc 1 d0 := by
    intro d hd
    obtain ⟨hdT,hdn⟩:=Finset.mem_sdiff.mp hd
    have hd1:= (Finset.mem_Icc.mp (Finset.mem_filter.mp hdT).1).1
    refine mem_Icc.mpr ⟨hd1,?_⟩
    by_contra h
    exact hdn (mem_filter.mpr ⟨hdT,by omega⟩)
  have hL : ∑ d∈T\B,w d ≤ ∑ d∈Icc 1 d0,(d/Nat.gcd d K)*ticketWeight n H d := by
    calc _ ≤ ∑ d∈T\B, (d/Nat.gcd d K)*ticketWeight n H d := by
          refine sum_le_sum fun d _=> Nat.mul_le_mul_right _ (min_le_left _ _)
         _ ≤ _ := sum_le_sum_of_subset hmid
  have hR : ∑ d∈B,w d ≤ ∑ d∈B,(n/(n.sqrt/M))*ticketWeight n H d :=
    sum_le_sum fun d _=>Nat.mul_le_mul_right _ (min_le_right _ _)
  have hl' := (Nat.mul_le_mul_left (2*Q) hL).trans (hlo n (le_trans (le_max_right _ _) hn))
  have hr' := (Nat.mul_le_mul_left (2*Q) hR).trans (hhi n (le_trans (le_max_left _ _) hn) E hED hE)
  have he:=Finset.sum_sdiff hBT (f:=w)
  change Q*(∑d∈T,w d)≤n
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  rw [←Nat.mul_assoc,←he,Nat.mul_add]
  omega
end SimonovitsSos
