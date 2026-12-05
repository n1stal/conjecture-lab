module
public import SSGraphTreeCount
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace SSGraphIntersections
open Finset Filter
open scoped Topology

lemma tree_max_pos {n:ℕ} (hn:2≤n) : 0<treeMax n :=
  lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) (tree_count_lower (by decide : 2≤2) hn)

lemma tree_log_upper {n:ℕ} (hn:2≤n) :
    Real.log (treeMax n) ≤ (n:ℝ)*(1+Real.log n) := by
  have hpos : 0<(treeMax n:ℝ) := by exact_mod_cast tree_max_pos hn
  have hnp : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h:=Real.log_le_log hpos (tree_count_exp_upper (n:=n) (by omega))
  rw [Real.log_pow,Real.log_mul (Real.exp_pos _).ne' hnp.ne',Real.log_exp] at h
  exact h

/-- Finite deficit from the leading entropy n log n, for any chosen
fixed backbone density 1/K. The denominator estimate uses n ≤ 2K floor(n/K). -/
lemma tree_log_finite_lower {n K:ℕ} (hK:2≤K) (hcut:2*K≤n) :
    (n:ℝ)*Real.log n ≤ Real.log (treeMax n) + ((n/K:ℕ):ℝ)*Real.log n
                       + (n:ℝ)*Real.log (2*(K:ℝ)) := by
  let b:=n/K
  have hKp:0<K:=by omega
  have hbn:b≤n:=Nat.div_le_self _ _
  have hb:2≤b:=(Nat.le_div_iff_mul_le hKp).mpr hcut
  have hbR:0<(b:ℝ):=Nat.cast_pos.mpr (by omega)
  have hnR:0<(n:ℝ):=Nat.cast_pos.mpr (by omega)
  have hKr:0<(K:ℝ):=Nat.cast_pos.mpr hKp
  have hlow:=tree_count_lower hb hbn
  have hlr : (b:ℝ)^(n-b) ≤ (treeMax n:ℝ) := by exact_mod_cast hlow
  have hl:=Real.log_le_log (pow_pos hbR _) hlr
  rw [Real.log_pow,Nat.cast_sub hbn] at hl
  have hnr : n≤(2*K)*b := by
    have hh:=Nat.div_add_mod n K
    have ht:=Nat.mod_lt n hKp
    change K*b+n%K=n at hh
    have hkb:K≤K*b:=by simpa using Nat.mul_le_mul_left K (show 1≤b by omega)
    nlinarith only [hh,ht,hkb]
  have hrr : (n:ℝ) ≤ (2*(K:ℝ))*(b:ℝ) := by exact_mod_cast hnr
  have hu:=Real.log_le_log hnR hrr
  rw [Real.log_mul (mul_pos (by norm_num) hKr).ne' hbR.ne'] at hu
  have hnb : (0:ℝ)≤(n:ℝ)-(b:ℝ) := sub_nonneg.mpr (by exact_mod_cast hbn)
  have hnon:=Real.log_nonneg (show 1≤2*(K:ℝ) by
    have hh:(2:ℝ)≤K:=by exact_mod_cast hK
    linarith)
  have hz:=mul_le_mul_of_nonneg_left hu hnb
  change _ ≤ Real.log (treeMax n) + (b:ℝ)*Real.log n + _ 
  nlinarith only [hz,hl,mul_nonneg hbR.le hnon]

/-- Simonovits–T. Sós (1980), Problem 7.3: the natural logarithm of the
maximum size of a family of n-vertex graphs in which the entire common
edge graph of any two distinct members is a tree is asymptotic to n log n. -/
theorem tree_intersections_log_asymptotic :
    Tendsto (fun n:ℕ=>Real.log (treeMax n)/((n:ℝ)*Real.log n)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK'⟩:=exists_nat_gt (max 2 (3/ε))
  have hKr : (2:ℝ)<K:=lt_of_le_of_lt (le_max_left _ _) hK'
  have hKn : 2≤K:=by exact_mod_cast hKr.le
  have hke : (3:ℝ)<(K:ℝ)*ε:=(div_lt_iff₀ hε).mp
    (lt_of_le_of_lt (le_max_right _ _) hK')
  have hker : 1≤(ε/3)*(K:ℝ):=by linarith
  let C:=Real.log (2*(K:ℝ))
  have hC:0≤C:=Real.log_nonneg (by linarith)
  have hg:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ev:∀ᶠ n:ℕ in atTop, (3*(C+1))/ε≤Real.log (n:ℝ) :=
    hg.eventually_ge_atTop _
  filter_upwards [Filter.eventually_ge_atTop (2*K),ev] with n hn hg'
  have hn2:2≤n:=by omega
  have hnR : 0<(n:ℝ):=Nat.cast_pos.mpr (by omega)
  have Hpos:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hden:=mul_pos hnR Hpos
  have hc:3*(C+1)≤Real.log (n:ℝ)*ε:=(div_le_iff₀ hε).mp hg'
  have hc' : C≤(ε/3)*Real.log (n:ℝ):=by linarith
  have hone:1≤(ε/3)*Real.log (n:ℝ):=by linarith
  let b:=n/K
  have hbn : (b:ℝ)*(K:ℝ)≤n := by exact_mod_cast (Nat.div_mul_le_self n K)
  have hb0 : (0:ℝ)≤b := Nat.cast_nonneg _
  have hb1 : (b:ℝ)≤(ε/3)*(n:ℝ) := by
    have h1:=mul_le_mul_of_nonneg_left hker hb0
    have h2:=mul_le_mul_of_nonneg_left hbn (show 0≤ε/3 by linarith)
    nlinarith only [h1,h2]
  have hf:=tree_log_finite_lower hKn hn
  change (n:ℝ)*Real.log n ≤ Real.log (treeMax n) + (b:ℝ)*Real.log n + (n:ℝ)*C at hf
  have htop:=tree_log_upper hn2
  have hnn:=mul_le_mul_of_nonneg_left hone hnR.le
  have hbb:=mul_le_mul_of_nonneg_right hb1 Hpos.le
  have hcc:=mul_le_mul_of_nonneg_left hc' hnR.le
  have hstrict:=mul_pos hε hden
  rw [Real.dist_eq,abs_lt]
  change -ε < Real.log (treeMax n)/((n:ℝ)*Real.log n)-1 ∧
      Real.log (treeMax n)/((n:ℝ)*Real.log n)-1 < ε
  constructor
  · apply (lt_sub_iff_add_lt).mpr
    apply (lt_div_iff₀ hden).mpr
    nlinarith only [hf,hbb,hcc,hstrict]
  · apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hden).mpr
    nlinarith only [htop,hnn,hstrict]

#print axioms tree_intersections_log_asymptotic
end SSGraphIntersections
