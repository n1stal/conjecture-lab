module
public import Concentration
@[expose] public section
namespace DowlingExtensions
open Finset
theorem pair_support_card {n : ℕ} (p : Fin n) :
    Fintype.card (PairSupport p)=2^(n-1) := by
  classical
  let T : Finset (Fin n) := univ.erase p
  let e : PairSupport p ≃ ↥T.powerset :=
    { toFun := fun s=>⟨s.val.erase p,mem_powerset.mpr (fun i hi=>mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ _⟩)⟩
      invFun := fun s=>⟨insert p s.val,mem_insert_self _ _⟩
      left_inv := fun s=>Subtype.ext (insert_erase s.property)
      right_inv := fun s=>Subtype.ext (erase_insert (fun h=>notMem_erase _ _ ((mem_powerset.mp s.property) h))) }
  rw [Fintype.card_congr e,Fintype.card_coe,card_powerset]
  simp [T]
theorem pair_abs_bound {n : ℕ} (p : Fin n) :
    (∑ s:PairSupport p, |2*(s.val.card:ℝ)-n|) ≤ Real.sqrt n*2^n := by
  classical
  let f : Finset (Fin n)→ℝ := fun s=>|2*(s.card:ℝ)-n|
  have he : (∑ s:PairSupport p,f s.val)=(∑ s∈(univ:Finset (Finset (Fin n))).filter (fun s=>p∈s),f s) := by
    symm
    exact sum_subtype _ (by simp) f
  change (∑ s:PairSupport p,f s.val)≤_
  rw [he]
  have h := centered_abs_sum (univ:Finset (Fin n))
  simp only [powerset_univ,card_univ,Fintype.card_fin] at h
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>abs_nonneg _)).trans h
theorem real_exponent_bound {n : ℕ} (p : Fin n) :
    (exponent p:ℝ) ≤ 2^n + ((n:ℝ)/2+2)*2^(n-1) + Real.sqrt n*2^n/2 := by
  classical
  unfold exponent
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum]
  have he : ∀ s:PairSupport p, ((max s.val.card (n-s.val.card)+2:ℕ):ℝ) =
      (n:ℝ)/2+2+|2*(s.val.card:ℝ)-n|/2 := by
    intro s
    have hs : s.val.card≤n := by simpa using card_le_univ (s:=s.val)
    rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_max,Nat.cast_sub hs]
    rcases le_total (2*(s.val.card:ℝ)) n with h|h
    · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
      ring
  simp_rw [he]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,pair_support_card,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [div_eq_mul_inv,←sum_mul]
  have h := pair_abs_bound p
  linarith
theorem upper_eventual (ε : ℝ) (he : 0<ε) :
    ∃ N:ℕ, ∀ n:ℕ, N≤n→∀ p:Fin n,(exponent p:ℝ)≤(1/2+ε)*n*2^(n-1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (8/ε) (4/ε^2))
  refine ⟨N+1,?_⟩
  intro n hn p
  have hn0 : 0<n := by omega
  have hnN : (N:ℝ)≤n := by exact_mod_cast (show N≤n by omega)
  have h1 : 8/ε < (n:ℝ) := (lt_of_le_of_lt (le_max_left _ _) hN).trans_le hnN
  have h2 : 4/ε^2 < (n:ℝ) := (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hnN
  have hc1 : 8 < ε*n := by
    have := (div_lt_iff₀ he).mp h1
    nlinarith
  have hc2 : 4 < ε^2*n := (div_lt_iff₀ (show 0<ε^2 by positivity)).mp h2 |>.trans_eq (mul_comm _ _)
  have hc3 : Real.sqrt n≤ ε*n/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hpos : (0:ℝ)<n := by exact_mod_cast hn0
      have hmul := mul_lt_mul_of_pos_right hc2 hpos
      nlinarith
  have hpow : (2:ℝ)^n=2*2^(n-1) := by
    rw [show n=n-1+1 by omega,pow_succ]
    simp [mul_comm]
  have h := real_exponent_bound p
  rw [hpow] at h
  apply h.trans
  have hx : 4+Real.sqrt n ≤ ε*n := by linarith
  have hM := mul_le_mul_of_nonneg_right hx (show (0:ℝ)≤2^(n-1) by positivity)
  linarith
end DowlingExtensions
