module
public import SSExtBase
@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- A floor-harmonic remainder negligible relative to n sqrt(n), without
invoking the logarithm: split at t² and at t(sqrt(n)+1). -/
theorem order_div_remainder (Q : ℕ) (hQ : 0<Q) :
    ∃ N : ℕ, ∀ n≥N, Q*(∑ d∈Icc 1 n, (n/d+1)) ≤ n*(n.sqrt+1) := by
  classical
  let t:=4*Q
  let A:=t*t
  have ht : 1≤t := by dsimp [t];omega
  have hA : 1≤A := Nat.mul_pos ht ht
  refine ⟨(t*t*t+1)^2,?_⟩
  intro n hn
  let H:=n.sqrt+1
  let B:=t*H
  have hH : 0<H := Nat.succ_pos _
  have hHbig : t*t*t+1≤n.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hn)
  have hHcube : t*t*t≤H := by dsimp [H];omega
  have htH : t≤H := by
    have ht2:=Nat.mul_le_mul_left t ht
    have ht3:=Nat.mul_le_mul_left (t*t) ht
    nlinarith
  have hns : n<H*H := by
    have h:=Nat.sqrt_le_add n
    dsimp [H]; nlinarith
  have hpoint (d : ℕ) (_ : d∈Icc 1 n) :
      t*(n/d) ≤ (if d≤A then t*n else 0)+(if d≤B then t*(n/A) else 0)+H := by
    by_cases ha : d≤A
    · simp only [ha,if_true]
      have h1:=Nat.mul_le_mul_left t (Nat.div_le_self n d)
      omega
    · simp only [ha,if_false,zero_add]
      by_cases hb : d≤B
      · simp only [hb,if_true]
        have h1 : n/d≤n/A := (Nat.le_div_iff_mul_le hA).mpr
          ((Nat.mul_le_mul_left (n/d) (show A≤d by omega)).trans (Nat.div_mul_le_self _ _))
        exact (Nat.mul_le_mul_left t h1).trans (Nat.le_add_right _ _)
      · simp only [hb,if_false,zero_add]
        have hdn:=(Nat.mul_le_mul_left (n/d) (show B≤d by omega)).trans (Nat.div_mul_le_self _ _)
        change (n/d)*(t*H)≤n at hdn
        by_contra hh
        have hg : H≤t*(n/d) := by omega
        nlinarith [Nat.mul_le_mul_right H hg]
  have sumcap (D c : ℕ) : (∑ d∈Icc 1 n, if d≤D then c else 0)≤D*c := by
    rw [←sum_filter]
    have hsub : ((Icc 1 n).filter (fun d=>d≤D))⊆Icc 1 D := by
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
    have hcard:=card_le_card hsub
    simp [Nat.card_Icc] at hcard
    simpa using Nat.mul_le_mul_right c hcard
  have hs := Finset.sum_le_sum hpoint
  rw [←mul_sum, sum_add_distrib, sum_add_distrib] at hs
  have hcard : (Icc 1 n).card = n := by simp [Nat.card_Icc]
  simp only [sum_const,nsmul_eq_mul,hcard,Nat.cast_id] at hs
  have hlow := sumcap A (t*n)
  have hmid := sumcap B (t*(n/A))
  have hm : B*(t*(n/A))≤n*H := by
    have z := Nat.mul_le_mul_right H (Nat.div_mul_le_self n A)
    dsimp [B,A] at * 
    nlinarith only [z]
  have hl : A*(t*n)≤n*H := by
    have z:=Nat.mul_le_mul_left n hHcube
    dsimp [A]
    nlinarith only [z]
  have hlast : t*n≤n*H := by nlinarith [Nat.mul_le_mul_right n htH]
  have hsum : (∑ d∈Icc 1 n,(n/d+1))=(∑ d∈Icc 1 n,n/d)+n := by simp [sum_add_distrib,hcard]
  rw [hsum]
  change Q*((∑ d∈Icc 1 n,n/d)+n) ≤ n*H
  have htotal : t*((∑ d∈Icc 1 n,n/d)+n)≤4*(n*H) := by
    rw [Nat.mul_add]
    omega
  change (4*Q)*((∑ d∈Icc 1 n,n/d)+n) ≤ 4*(n*H) at htotal
  rw [Nat.mul_assoc] at htotal
  omega

theorem order_cell_remainder {n d : ℕ} (hd : 0<d) :
    ((n:ℝ)/(d:ℝ))^2/4 ≤ (upperCell n d:ℝ) ∧
    (upperCell n d:ℝ) ≤ ((n:ℝ)/(d:ℝ))^2/4 + 3*((n/d:ℕ)+1:ℝ) := by
  let q := n/d
  have hpos : (0:ℝ)<d := by exact_mod_cast hd
  have hl0 : q*d≤n := Nat.div_mul_le_self _ _
  have hh0 : n<d*(q+1) := Nat.lt_mul_div_succ _ hd
  have hl : (q:ℝ)≤(n:ℝ)/d := (le_div_iff₀ hpos).mpr (by exact_mod_cast hl0)
  have hh : (n:ℝ)/d≤(q:ℝ)+1 := (div_le_iff₀ hpos).mpr (by
    exact_mod_cast (show n≤(q+1)*d by nlinarith))
  have hb : 4*upperCell n d≤(q+3)^2 := by
    unfold upperCell
    simpa [Nat.mul_comm] using Nat.div_mul_le_self ((q+3)^2) 4
  have ht : (q+3)^2<4*(upperCell n d+1) := Nat.lt_mul_div_succ _ (by decide)
  have hbR : 4*(upperCell n d:ℝ) ≤ ((q:ℝ)+3)^2 := by exact_mod_cast hb
  have htR : ((q:ℝ)+3)^2 < 4*((upperCell n d:ℝ)+1) := by exact_mod_cast ht
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg _
  have hx0 : (0:ℝ)≤(n:ℝ)/d := by positivity
  have hs1:=sq_le_sq' (by linarith : -((q:ℝ)+1)≤(n:ℝ)/d) hh
  have hs2:=sq_le_sq' (by linarith : -((n:ℝ)/d)≤(q:ℝ)) hl
  change _ ∧ (upperCell n d:ℝ) ≤ _ +3*((q:ℝ)+1)
  constructor <;> nlinarith

end SimonovitsSos

