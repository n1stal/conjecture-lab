module
public import Score
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section
namespace BinaryMW
open scoped BigOperators Topology
open Filter
noncomputable section

def weightedBinom (n k:ℕ):ℝ:=(2:ℝ)^k*(n.choose k:ℝ)

theorem weighted_succ_mul (n k:ℕ):
    weightedBinom n (k+1)*(k+1:ℕ)=2*(n-k:ℕ)*weightedBinom n k:=by
  have hc: (n.choose (k+1):ℝ)*(k+1:ℕ)=(n.choose k:ℝ)*(n-k:ℕ):=by
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold weightedBinom
  rw [pow_succ]
  calc
    _ = 2*(2:ℝ)^k*((n.choose (k+1):ℝ)*(k+1:ℕ)):=by ring
    _ = _:=by rw [hc];ring

theorem weighted_up (m k:ℕ)(hk:k<2*m):
    weightedBinom (3*m) k≤weightedBinom (3*m) (k+1):=by
  have h: k+1≤2*(3*m-k):=by omega
  have hc:(k+1:ℕ)≤(2:ℝ)*(3*m-k:ℕ):=by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show 0<((k+1:ℕ):ℝ) by positivity)
  rw [weighted_succ_mul]
  calc
    _ ≤ weightedBinom (3*m) k*(2*(3*m-k:ℕ)) :=
      mul_le_mul_of_nonneg_left hc (by unfold weightedBinom;positivity)
    _ = _:=by ring

theorem weighted_down (m k:ℕ)(hk:2*m≤k):
    weightedBinom (3*m) (k+1)≤weightedBinom (3*m) k:=by
  have h: 2*(3*m-k)≤k+1:=by omega
  have hc:(2:ℝ)*(3*m-k:ℕ)≤(k+1:ℕ):=by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show 0<((k+1:ℕ):ℝ) by positivity)
  rw [weighted_succ_mul]
  calc
    _ ≤ ((k+1:ℕ):ℝ)*weightedBinom (3*m) k :=
      mul_le_mul_of_nonneg_right hc (by unfold weightedBinom;positivity)
    _ = _:=by ring

theorem weighted_low_interval (m a b:ℕ)(hab:a≤b)(hb:b≤2*m):
    weightedBinom (3*m) a≤weightedBinom (3*m) b:=by
  induction b,hab using Nat.le_induction with
  | base => exact le_refl _
  | succ j hj ih => exact (ih (by omega)).trans (weighted_up m j (by omega))

theorem weighted_high_interval (m a b:ℕ)(hab:a≤b)(ha:2*m≤a):
    weightedBinom (3*m) b≤weightedBinom (3*m) a:=by
  induction b,hab using Nat.le_induction with
  | base => exact le_refl _
  | succ j hj ih => exact (weighted_down m j (by omega)).trans ih

theorem weighted_peak (m k:ℕ):
    weightedBinom (3*m) k≤weightedBinom (3*m) (2*m):=by
  by_cases hk:k≤2*m
  · exact weighted_low_interval m k _ hk (le_refl _)
  · exact weighted_high_interval m _ k (by omega) (le_refl _)

theorem weighted_binom_lower (m:ℕ):
    (3:ℝ)^(3*m)≤((3*m+1:ℕ):ℝ)*weightedBinom (3*m) (2*m):=by
  have h:=add_pow (2:ℝ) 1 (3*m)
  simp only [one_pow,mul_one,show (2:ℝ)+1=3 by norm_num] at h
  rw [h]
  calc
    _ = ∑k∈Finset.range (3*m+1),weightedBinom (3*m) k:=by rfl
    _ ≤ ∑_k∈Finset.range (3*m+1),weightedBinom (3*m) (2*m):=
      Finset.sum_le_sum (fun k _=>weighted_peak m k)
    _ = _:=by simp [Finset.sum_const,nsmul_eq_mul]

theorem exists_m_growth (g:ℝ)(hg:0<g)(hg9:g<9):
    ∃m:ℕ,0<m ∧ 4096*g^(3*m)<((2:ℝ)^(2*m)*((3*m).choose (2*m):ℝ)/8)^2:=by
  have hr:1<9/g:= (one_lt_div hg).mpr hg9
  have hr3:1<(9/g)^3:=by nlinarith [sq_nonneg (9/g-1),mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg (9/g))]
  have hl:=tendsto_pow_const_div_const_pow_of_one_lt 2 hr3
  have hev:=hl.eventually_lt_const (show (0:ℝ)<1/4194304 by norm_num)
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp hev
  let m:=max N 1
  have hm:0<m:=by dsimp[m];omega
  have hsmall:=hN m (by dsimp[m];omega)
  have hpos:0<((9/g)^3)^m:=pow_pos (pow_pos (div_pos (by norm_num) hg) _) _
  have hgap:4194304*(m:ℝ)^2<((9/g)^3)^m:=by
    have H:((m:ℝ)^2)<(1/4194304:ℝ)*((9/g)^3)^m:=(div_lt_iff₀ hpos).mp hsmall
    linarith
  rw [←pow_mul] at hgap
  have hmR:1≤(m:ℝ):=by exact_mod_cast (show 1≤m by omega)
  have hb:((3*m+1:ℕ):ℝ)^2≤16*(m:ℝ)^2:=by
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (show 0≤(7:ℝ)*(m:ℝ)+1 by positivity)]
  have hgap2:262144*((3*m+1:ℕ):ℝ)^2<(9/g)^(3*m):=by
    linarith
  rw [div_pow] at hgap2
  have hmul:262144*((3*m+1:ℕ):ℝ)^2*g^(3*m)<(9:ℝ)^(3*m):=
    (lt_div_iff₀ (pow_pos hg _)).mp hgap2
  have hlt:=weighted_binom_lower m
  have h0:0≤(3:ℝ)^(3*m):=by positivity
  have h1:0≤((3*m+1:ℕ):ℝ)*weightedBinom (3*m) (2*m):=h0.trans hlt
  have hs:(9:ℝ)^(3*m)≤((3*m+1:ℕ):ℝ)^2*(weightedBinom (3*m) (2*m))^2:=by
    calc
      _ = ((3:ℝ)^(3*m))^2:=by rw [←pow_mul,show (9:ℝ)=3^2 by norm_num,←pow_mul];congr 1;omega
      _ ≤ (((3*m+1:ℕ):ℝ)*weightedBinom (3*m) (2*m))^2:=by nlinarith
      _ = _:=by ring
  have H:262144*g^(3*m)<(weightedBinom (3*m) (2*m))^2:=by
    apply lt_of_mul_lt_mul_left _ (show 0≤((3*m+1:ℕ):ℝ)^2 by positivity)
    calc
      _ = 262144*((3*m+1:ℕ):ℝ)^2*g^(3*m):=by ring
      _ < _:=hmul.trans_le hs
  refine ⟨m,hm,?_⟩
  unfold weightedBinom at H
  nlinarith

#print axioms exists_m_growth
end
end BinaryMW
