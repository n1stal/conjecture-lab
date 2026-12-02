module

public import FiveSafeScalar
public import FiveRatioTable
public import NegativeFinite

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def betaSafeN : ℕ→ℕ
  | 9 => 90689425
  | 10 => 91756403
  | 11 => 92611566
  | 12 => 93310956
  | 13 => 93892779
  | 14 => 94383877
  | 15 => 94803604
  | 16 => 95166240
  | 17 => 95482536
  | 18 => 95760730
  | 19 => 96007234
  | 20 => 96227111
  | 21 => 96424409
  | 22 => 96602402
  | 23 => 96763764
  | 24 => 96910700
  | 25 => 97045045
  | 26 => 97168338
  | 27 => 97281877
  | 28 => 97386768
  | 29 => 97483954
  | _ => 0

def safeLamR (n:ℕ):ℚ:=1-(66/100:ℚ)/((n:ℚ)-1/5-(66/100:ℚ)*harmonicR (n-2))

theorem cast_safeLamR (n:ℕ):(safeLamR n:ℝ)=safeLam n:=by
  unfold safeLamR safeLam safeE safeDen
  push_cast
  rw [cast_harmonicR]

theorem safe_table_integer :
    ∀ i:Fin 30,9≤ i.val→((betaSafeN i.val:ℚ)/100000000≤ safeLamR i.val) ∧
      4*i.val*betaSafeN i.val≤(4*i.val-1)*100000000:=by
  decide +kernel

theorem beta_safe_lower {n:ℕ}(hn:9≤ n)(hN:n≤ 29):
    ((betaSafeN n:ℝ)/100000000)≤ min (naturalBeta n a5) (naturalBeta n (-b5)):=by
  let i:Fin 30:=⟨n,by omega⟩
  obtain ⟨hNeg,hPos⟩:=safe_table_integer i hn
  apply le_min
  · apply le_trans _ (positive31_lower (by omega) a5 (by linarith [a5_bounds.1]) (by linarith [a5_bounds.2]))
    change 4*n*betaSafeN n≤(4*n-1)*100000000 at hPos
    have hR:(4*(n:ℝ))*(betaSafeN n:ℝ)≤((4*n-1:ℕ):ℝ)*100000000:=by exact_mod_cast hPos
    rw [Nat.cast_sub (by omega :1≤ 4*n),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hR
    apply (div_le_iff₀ (by norm_num :0<(100000000:ℝ))).mpr
    apply (mul_le_mul_iff_of_pos_right (show 0< 4*(n:ℝ) by positivity)).mp
    have hEq:(1-1/(4*(n:ℝ)))*100000000*(4*(n:ℝ))=(4*(n:ℝ)-1)*100000000:=by field_simp
    rw [hEq]
    nlinarith only [hR]
  · have hR:((((betaSafeN n:ℚ)/100000000):ℚ):ℝ)≤(safeLamR n:ℝ):=by exact_mod_cast hNeg
    rw [cast_safeLamR] at hR
    push_cast at hR
    exact hR.trans (safe_neg_beta (by omega))

theorem safe_many_ratio (n:ℕ)(hn:10≤ n)(hN:n≤ 16):
    ((n:ℝ)-1)*((betaUpperN n:ℝ)/100000000)≤(n:ℝ)*((betaSafeN (n-1):ℝ)/100000000):=by
  interval_cases n <;> norm_num [betaUpperN,betaSafeN]

theorem safe_five_ratio_integer : ∀ n:Fin 31,17≤ n.val→(n.val-1)*betaUpperN n.val <
    (n.val-4)*betaSafeN (n.val-1)+4*min (betaSafeN (n.val-1)) (gammaLowerN (n.val-1)):=by
  decide +kernel

theorem safe_five_ratio {n:ℕ}(hn:17≤ n)(hN:n≤ 30):
    ((n:ℝ)-1)*((betaUpperN n:ℝ)/100000000) <
      ((n:ℝ)-4)*((betaSafeN (n-1):ℝ)/100000000)+
      4*min ((betaSafeN (n-1):ℝ)/100000000) ((gammaLowerN (n-1):ℝ)/100000000):=by
  let i:Fin 31:=⟨n,by omega⟩
  have h:=safe_five_ratio_integer i hn
  change (n-1)*betaUpperN n < (n-4)*betaSafeN (n-1)+4*min (betaSafeN (n-1)) (gammaLowerN (n-1)) at h
  have hR: (((n-1:ℕ):ℝ)*(betaUpperN n:ℝ))<(((n-4:ℕ):ℝ)*(betaSafeN (n-1):ℝ))+
    4*((min (betaSafeN (n-1)) (gammaLowerN (n-1)):ℕ):ℝ):=by exact_mod_cast h
  rw [Nat.cast_sub (by omega :1≤ n),Nat.cast_sub (by omega :4≤ n),Nat.cast_one,Nat.cast_ofNat,Nat.cast_min] at hR
  rw [min_div_div_right (by norm_num:0≤(100000000:ℝ))]
  linarith

#print axioms beta_safe_lower
#print axioms safe_five_ratio
end
end Pancake
