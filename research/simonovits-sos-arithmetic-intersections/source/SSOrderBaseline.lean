module
public import SSOrderBaselineNat
public import SSOrderBaselineTail
@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- The exact one-direction envelope has the Basel main term with
rounding error o(n sqrt(n)), in an explicit integer-quantified form. -/
theorem upperCell_basel_baseline : ∀ Q : ℕ, 0<Q → ∃ N : ℕ, ∀ n≥N,
    (Q:ℝ)*|((∑ d∈Icc 1 n,upperCell n d : ℕ):ℝ)-
      (Real.pi^2/24)*(n:ℝ)^2| ≤ (n:ℝ)*(n.sqrt+1) := by
  classical
  intro Q hQ
  obtain ⟨N,hN⟩:=order_div_remainder (3*Q) (by omega)
  refine ⟨N+1,?_⟩
  intro n hn
  have hnp : 0<n := by omega
  have hnr : (0:ℝ)<n := by exact_mod_cast hnp
  let A := Icc 1 n
  let U : ℝ := ((∑ d∈A,upperCell n d : ℕ):ℝ)
  let T := ∑ d∈A,(1:ℝ)/(d:ℝ)^2
  let E := ∑ d∈A,(n/d+1)
  let M := (Real.pi^2/24)*(n:ℝ)^2
  have hU : U=∑ d∈A,(upperCell n d:ℝ) := by simp [U]
  have hE : (E:ℝ)=∑ d∈A,((n/d:ℕ)+1:ℝ) := by simp [E]
  have heq : (∑ d∈A,((n:ℝ)/(d:ℝ))^2/4) = ((n:ℝ)^2/4)*T := by
    dsimp only [T]
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  have hlow : ((n:ℝ)^2/4)*T≤U := by
    rw [←heq,hU]
    exact sum_le_sum fun d hd=>(order_cell_remainder (n:=n) (mem_Icc.mp hd).1).1
  have hupp : U≤((n:ℝ)^2/4)*T+3*(E:ℝ) := by
    rw [hU,←heq,hE,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun d hd=>(order_cell_remainder (n:=n) (mem_Icc.mp hd).1).2
  obtain ⟨ht1,ht2⟩:=order_basel_tail hnp
  change T≤Real.pi^2/6 at ht1
  change Real.pi^2/6≤T+1/(n:ℝ) at ht2
  have hw : (0:ℝ)≤(n:ℝ)^2/4 := by positivity
  have h1:=mul_le_mul_of_nonneg_left ht1 hw
  have h2:=mul_le_mul_of_nonneg_left ht2 hw
  have hninv : (n:ℝ)^2*(1/(n:ℝ))=(n:ℝ) := by field_simp
  have hE0 : n≤E := by
    have hh : (∑ _d∈A,(1:ℕ))≤E := sum_le_sum (by intro d _; exact Nat.succ_le_succ (Nat.zero_le (n/d)))
    simpa [A,Nat.card_Icc] using hh
  have hER : (n:ℝ)≤(E:ℝ) := by exact_mod_cast hE0
  have h_abs : |U-M|≤3*(E:ℝ) := by
    apply abs_le.mpr
    dsimp [M]
    constructor <;> nlinarith
  have bound := hN n (by omega)
  change 3*Q*E ≤ n*(n.sqrt+1) at bound
  have br : (3:ℝ)*Q*(E:ℝ) ≤ (n:ℝ)*(n.sqrt+1) := by exact_mod_cast bound
  change (Q:ℝ)*|U-M| ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h_abs (Nat.cast_nonneg Q : (0:ℝ)≤Q)]

end SimonovitsSos

