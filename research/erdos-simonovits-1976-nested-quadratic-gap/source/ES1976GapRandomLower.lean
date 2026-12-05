module
public import ES1976GapAlteration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

/-! A rounded finite random experiment and the actual forbidden-graph extremal
number, with all sufficiently large host orders (not just a subsequence). -/

open Filter Finset
open scoped SimpleGraph Topology

namespace ErdosSimonovits1976

/-- The quantitative edge-minus-rectangle expectation is positive uniformly at
all host orders at least two. -/
private theorem rounded_expectation (s n : ℕ) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    ∃ m q R : ℕ, m + q = n ∧ 0 < R ∧
      (1/100:ℝ) * (n:ℝ) ^ (2-2/((s:ℝ)+1)) ≤
      (m:ℝ)*q/(R:ℝ) - (m:ℝ)^s*(q:ℝ)^s/(R:ℝ)^(s*s) := by
  let m := n/2
  let q := n-m
  let β : ℝ := 2/((s:ℝ)+1)
  let T : ℝ := (n:ℝ)^β
  let R : ℕ := ⌈8*T⌉₊
  let A : ℝ := (n:ℝ)^(2-β)
  have hmn : m ≤ n := Nat.div_le_self _ _
  have hqn : q ≤ n := Nat.sub_le _ _
  have hsum : m+q=n := Nat.add_sub_of_le hmn
  have hm3 : n ≤ 3*m := by
    dsimp [m]
    have := Nat.mod_lt n (by decide : 0 < 2)
    have := Nat.div_add_mod n 2
    omega
  have hq2 : n ≤ 2*q := by
    dsimp [q,m]
    have := Nat.div_add_mod n 2
    omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsp : (0:ℝ) < (s:ℝ)+1 := by positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hT : 1 ≤ T := Real.one_le_rpow hn1 hβ.le
  have hTp : 0 < T := by linarith
  have hRlo : 8*T ≤ (R:ℝ) := Nat.le_ceil _
  have hRhi : (R:ℝ) ≤ 9*T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 8*T by positivity)
    change (R:ℝ) < 8*T+1 at h
    linarith
  have hRp : (0:ℝ) < R := by linarith
  have hRnat : 0 < R := by exact_mod_cast hRp
  have hApos : 0 < A := Real.rpow_pos_of_pos hnp _
  have hm3r : (n:ℝ)/3 ≤ m := by
    have hh : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast hm3
    linarith
  have hq2r : (n:ℝ)/2 ≤ q := by
    have hh : (n:ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast hq2
    linarith
  have hprod : (n:ℝ)^2/6 ≤ (m:ℝ)*q := calc
    (n:ℝ)^2/6 = ((n:ℝ)/3)*((n:ℝ)/2) := by ring
    _ ≤ (m:ℝ)*q := mul_le_mul hm3r hq2r (by positivity) (by positivity)
  have hAeq : (n:ℝ)^2/T=A := by
    dsimp [T,A]
    rw [Real.rpow_sub hnp,Real.rpow_two]
  have he : A/54 ≤ (m:ℝ)*q/(R:ℝ) := calc
    A/54 = ((n:ℝ)^2/6)/(9*T) := by
      rw [←hAeq,div_mul_eq_div_div_swap]
      ring
    _ ≤ ((n:ℝ)^2/6)/(R:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hRp hRhi
    _ ≤ (m:ℝ)*q/(R:ℝ) := div_le_div_of_nonneg_right hprod hRp.le
  have hmnR : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hqnR : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hnum : (m:ℝ)^s*(q:ℝ)^s ≤ (n:ℝ)^s*(n:ℝ)^s :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hmnR _)
      (pow_le_pow_left₀ (by positivity) hqnR _) (by positivity) (by positivity)
  have hden : (8*T)^(s*s) ≤ (R:ℝ)^(s*s) :=
    pow_le_pow_left₀ (by positivity) hRlo _
  have hratio : (n:ℝ)^s*(n:ℝ)^s/T^(s*s)=A := by
    rw [←pow_add,←Real.rpow_natCast (n:ℝ) (s+s)]
    have hpow : T^(s*s)=(n:ℝ)^(β*((s*s:ℕ):ℝ)) := by
      dsimp [T]
      rw [Real.rpow_mul_natCast hnp.le]
    rw [hpow,←Real.rpow_sub hnp]
    congr 1
    dsimp [A,β]
    push_cast
    field_simp [ne_of_gt hsp]; ring
  have h8 : (4096:ℝ) ≤ (8:ℝ)^(s*s) := by
    have hss : 4 ≤ s*s := by
      calc 4=2*2 := by decide
           _≤s*s := Nat.mul_le_mul hs hs
    calc (4096:ℝ)=(8:ℝ)^4 := by norm_num
         _≤(8:ℝ)^(s*s) := pow_le_pow_right₀ (by norm_num) hss
  have hb : (m:ℝ)^s*(q:ℝ)^s/(R:ℝ)^(s*s) ≤ A/4096 := calc
    _ ≤ (n:ℝ)^s*(n:ℝ)^s/(R:ℝ)^(s*s) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (n:ℝ)^s*(n:ℝ)^s/(8*T)^(s*s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = A/(8:ℝ)^(s*s) := by
      rw [mul_pow,div_mul_eq_div_div_swap,hratio]
    _ ≤ A/4096 := div_le_div_of_nonneg_left hApos.le (by norm_num) h8
  refine ⟨m,q,R,hsum,hRnat,?_⟩
  change (1/100:ℝ)*A ≤ _
  linarith

/-- Random bipartite graph, followed by actual forbidden-rectangle deletion.
The extremal number is the native Mathlib number for ordinary graph copies. -/
theorem bipartite_ex_lower (s : ℕ) (hs : 2 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(2-2/((s:ℝ)+1)) ≤
      (SimpleGraph.extremalNumber n (KB s s):ℝ) := by
  classical
  refine ⟨1/100,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  obtain ⟨m,q,R,hmq,hR,hbound⟩ := rounded_expectation s n hs hn
  obtain ⟨E,hE⟩ := exists_edges_expectation m q s R hR
  obtain ⟨F,_,hfreeRects,hcard⟩ := erase_bad_rectangles (show 0 < s by omega) E
  have hfree := crossGraph_free_of_no_rectangles (show 0 < s by omega) F hfreeRects
  have hcount := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  rw [crossGraph_edge_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hmq] at hcount
  have hcardR : (E.card:ℝ) ≤ (F.card:ℝ)+(badRects s E).card := by exact_mod_cast hcard
  have hcountR : (F.card:ℝ) ≤ (SimpleGraph.extremalNumber n (KB s s):ℝ) := by exact_mod_cast hcount
  linarith

end ErdosSimonovits1976
