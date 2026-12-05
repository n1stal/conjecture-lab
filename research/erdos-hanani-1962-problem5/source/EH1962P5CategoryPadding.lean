module
public import EH1962P5Pairs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

private def dyadicRem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => 2*dyadicRem x n - (if 0≤dyadicRem x n then 1 else -1)

private def dyadicChoice (x : ℝ) (n : ℕ) : ℝ :=
  if 0≤dyadicRem x n then 1 else -1

private theorem dyadicChoice_sign (x : ℝ) (n : ℕ) :
    dyadicChoice x n = -1 ∨ dyadicChoice x n = 1 := by
  unfold dyadicChoice
  split <;> simp

private theorem dyadicRem_bound {x : ℝ} (hx : |x|≤1) (n : ℕ) :
    |dyadicRem x n|≤1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h := abs_le.mp ih
    simp only [dyadicRem]
    split <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem dyadicChoice_sum {x : ℝ} (hx : |x|≤1) :
    (∑' n : ℕ, dyadicChoice x n*((1/2:ℝ)^(n+1)))=x := by
  have hs : Summable (fun n : ℕ => dyadicChoice x n*((1/2:ℝ)^(n+1))) := by
    have hg : Summable (fun n : ℕ => (1/2:ℝ)^(n+1)) :=
      (summable_nat_add_iff 1).mpr summable_geometric_two
    apply Summable.of_norm_bounded hg
    intro n
    have ha : |dyadicChoice x n|=1 := by
      rcases dyadicChoice_sign x n with h|h <;> rw [h] <;> norm_num
    rw [Real.norm_eq_abs,abs_mul,ha,abs_of_nonneg (by positivity : 0≤(1/2:ℝ)^(n+1)),one_mul]
  have htel (n : ℕ) :
      (∑ k ∈ Finset.range n, dyadicChoice x k*((1/2:ℝ)^(k+1))) =
        x-(1/2:ℝ)^n*dyadicRem x n := by
    induction n with
    | zero => simp [dyadicRem]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      change x-(1/2:ℝ)^n*dyadicRem x n+dyadicChoice x n*(1/2:ℝ)^(n+1) =
        x-(1/2:ℝ)^(n+1)*(2*dyadicRem x n-dyadicChoice x n)
      rw [pow_succ]
      ring
  have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hremabs : Tendsto (fun n : ℕ => |(1/2:ℝ)^n*dyadicRem x n|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hpow
    apply Eventually.of_forall
    intro n
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(1/2:ℝ)^n)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (dyadicRem_bound hx n) (by positivity : 0≤(1/2:ℝ)^n)
  have hrem : Tendsto (fun n : ℕ => (1/2:ℝ)^n*dyadicRem x n) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hremabs)
  have hpref : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, dyadicChoice x k*(1/2:ℝ)^(k+1)) atTop (𝓝 x) := by
    convert (tendsto_const_nhds (x:=x)).sub hrem using 1
    · funext n
      exact htel n
    · ring
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hpref

/-- Independent summable padding on the times congruent to 3 mod 4.
No square or successor of a square has this residue. -/
def categoryPad (C : ℝ) (n : ℕ) : ℝ :=
  if n%4=3 then C*(1/2:ℝ)^(n/4+1) else 0

theorem categoryPad_nonneg {C : ℝ} (hC : 0≤C) (n : ℕ) :
    0≤categoryPad C n := by
  unfold categoryPad
  split <;> positivity

private theorem square_residue (j : ℕ) : j*j%4=0 ∨ j*j%4=1 := by
  have hlt := Nat.mod_lt j (by decide : 0<4)
  have h : j%4=0∨j%4=1∨j%4=2∨j%4=3 := by omega
  rw [Nat.mul_mod]
  rcases h with h|h|h|h <;> rw [h] <;> norm_num

theorem pairSeries_mod_three_zero (δ : ℕ→ℝ) {n : ℕ} (hn : n%4=3) :
    pairSeries δ n=0 := by
  apply pairSeries_off
  intro j _
  have hsq := square_residue j
  constructor
  · intro he
    rw [he] at hn
    omega
  · intro he
    rw [he,Nat.add_mod] at hn
    rcases hsq with h|h <;> rw [h] at hn <;> norm_num at hn

private theorem categoryPad_partial (C : ℝ) (ε : ℕ→ℝ) (n : ℕ) :
    partialSum (categoryPad C) ε n =
      ∑ t ∈ Finset.range ((n+1)/4), ε (4*t+3)*(C*(1/2:ℝ)^(t+1)) := by
  unfold partialSum
  let I := (Finset.Icc 1 n).filter (fun k => k%4=3)
  have hfilter : (∑ k ∈ Finset.Icc 1 n,ε k*categoryPad C k) =
      ∑ k ∈ I, ε k*categoryPad C k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k%4=3 <;> simp [categoryPad,h]
  rw [hfilter]
  symm
  apply Finset.sum_bij (fun t _=>4*t+3)
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro t ht s hs eq
    omega
  · intro k hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk₁
    refine ⟨k/4,Finset.mem_range.mpr (by omega),by omega⟩
  · intro t ht
    have h₁ : (4*t+3)%4=3 := by omega
    have h₂ : (4*t+3)/4=t := by omega
    rw [categoryPad,ite_eq_left h₁,h₂]

private theorem pad_geometric_sum (C : ℝ) :
    (∑' t : ℕ, C*(1/2:ℝ)^(t+1))=C := by
  simp_rw [pow_succ]
  rw [tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)]; ring

private theorem pad_sign_summable {C : ℝ} (hC : 0≤C) {ε : ℕ→ℝ} (hs : Signed ε) :
    Summable (fun t : ℕ => ε (4*t+3)*(C*(1/2:ℝ)^(t+1))) := by
  have hg : Summable (fun t : ℕ => C*(1/2:ℝ)^(t+1)) :=
    ((summable_nat_add_iff 1).mpr summable_geometric_two).mul_left C
  apply Summable.of_norm_bounded hg
  intro t
  have ha : |ε (4*t+3)|=1 := by
    rcases hs (4*t+3) (by omega) with h|h <;> rw [h] <;> norm_num
  rw [Real.norm_eq_abs,abs_mul,ha,abs_of_nonneg (by positivity : 0≤C*(1/2:ℝ)^(t+1)),one_mul]

private theorem pad_tendsto_sum {C : ℝ} (hC : 0≤C) {ε : ℕ→ℝ} (hs : Signed ε) :
    Tendsto (partialSum (categoryPad C) ε) atTop
      (𝓝 (∑' t : ℕ, ε (4*t+3)*(C*(1/2:ℝ)^(t+1)))) := by
  have hq : Tendsto (fun n : ℕ => (n+1)/4) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (4*N)] with n hn
    omega
  have h := (pad_sign_summable hC hs).hasSum.tendsto_sum_nat.comp hq
  convert h using 1
  funext n
  exact categoryPad_partial C ε n

private theorem pad_sum_bound {C : ℝ} (hC : 0≤C) {ε : ℕ→ℝ} (hs : Signed ε) :
    |∑' t : ℕ, ε (4*t+3)*(C*(1/2:ℝ)^(t+1))|≤C := by
  calc
    _ ≤ ∑' t : ℕ, |ε (4*t+3)*(C*(1/2:ℝ)^(t+1))| := by
      have hnorm : Summable (fun t : ℕ => ‖ε (4*t+3)*(C*(1/2:ℝ)^(t+1))‖) := by
        have h := (pad_sign_summable hC hs).abs
        simpa only [Real.norm_eq_abs] using h
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ = ∑' t : ℕ, C*(1/2:ℝ)^(t+1) := by
      congr 1
      funext t
      have ha : |ε (4*t+3)|=1 := by
        rcases hs (4*t+3) (by omega) with h|h <;> rw [h] <;> norm_num
      rw [abs_mul,ha,abs_of_nonneg (by positivity : 0≤C*(1/2:ℝ)^(t+1)),one_mul]
    _ = C := pad_geometric_sum C

private theorem categoryPad_any_sign {C : ℝ} (hC : 0≤C) {ε : ℕ→ℝ} (hs : Signed ε) :
    ∃ l : ℝ, |l|≤C ∧ Tendsto (cesaro (categoryPad C) ε) atTop (𝓝 l) := by
  refine ⟨∑' t : ℕ, ε (4*t+3)*(C*(1/2:ℝ)^(t+1)),
    pad_sum_bound hC hs,?_⟩
  exact oneBasedMean_tendsto (pad_tendsto_sum hC hs)

private theorem categoryPad_attain {C l : ℝ} (hC : 0<C) (hl : |l|≤C) :
    ∃ ε : ℕ→ℝ, Signed ε ∧ Tendsto (cesaro (categoryPad C) ε) atTop (𝓝 l) := by
  let x := l/C
  have hx : |x|≤1 := by
    dsimp [x]
    rw [abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    exact hl
  let ε : ℕ→ℝ := fun n => dyadicChoice x (n/4)
  have hs : Signed ε := fun n _ => dyadicChoice_sign x (n/4)
  have hsum : (∑' t : ℕ, ε (4*t+3)*(C*(1/2:ℝ)^(t+1)))=l := by
    have hfun : (fun t : ℕ => ε (4*t+3)*(C*(1/2:ℝ)^(t+1))) =
        (fun t : ℕ => C*(dyadicChoice x t*(1/2:ℝ)^(t+1))) := by
      funext t
      dsimp [ε]
      rw [show (4*t+3)/4=t by omega]
      ring
    rw [hfun,tsum_mul_left,dyadicChoice_sum hx]
    dsimp [x]
    field_simp [ne_of_gt hC]
  refine ⟨ε,hs,?_⟩
  have h := oneBasedMean_tendsto (pad_tendsto_sum hC.le hs)
  rw [hsum] at h
  exact h

private theorem partialSum_add_terms (a c ε : ℕ→ℝ) (n : ℕ) :
    partialSum (fun k=>a k+c k) ε n=partialSum a ε n+partialSum c ε n := by
  simp only [partialSum,mul_add,Finset.sum_add_distrib]

private theorem cesaro_add_terms (a c ε : ℕ→ℝ) (n : ℕ) :
    cesaro (fun k=>a k+c k) ε n=cesaro a ε n+cesaro c ε n := by
  simp only [cesaro,partialSum_add_terms,Finset.sum_add_distrib,add_div]

/-- Because padding and pair terms have disjoint supports, the full
attainable set is precisely the sum with the closed signed interval. -/
theorem pairSeries_padded_iff (δ : ℕ→ℝ) {C : ℝ} (hC : 0<C) (t : ℝ) :
    t∈attainable (fun n=>pairSeries δ n+categoryPad C n) ↔
      ∃ l r : ℝ, l∈attainable (pairSeries δ) ∧ |r|≤C ∧ t=l+r := by
  constructor
  · rintro ⟨ε,hs,h⟩
    obtain ⟨r,hr,hpad⟩ := categoryPad_any_sign hC.le hs
    have hp : Tendsto (cesaro (pairSeries δ) ε) atTop (𝓝 (t-r)) := by
      have hdiff := h.sub hpad
      convert hdiff using 1
      funext n
      rw [cesaro_add_terms,add_sub_cancel_right]
    exact ⟨t-r,r,⟨ε,hs,hp⟩,hr,by ring⟩
  · rintro ⟨l,r,⟨ε,hε,hpair⟩,hr,rfl⟩
    obtain ⟨ζ,hζ,hpad⟩ := categoryPad_attain hC hr
    let ξ : ℕ→ℝ := fun n => if n%4=3 then ζ n else ε n
    have hξ : Signed ξ := by
      intro n hn
      by_cases h : n%4=3
      · simpa [ξ,h] using hζ n hn
      · simpa [ξ,h] using hε n hn
    have hpair' : ∀ n, partialSum (pairSeries δ) ξ n=partialSum (pairSeries δ) ε n := by
      intro n
      unfold partialSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : k%4=3
      · rw [pairSeries_mod_three_zero δ h]
        simp
      · simp [ξ,h]
    have hpad' : ∀ n, partialSum (categoryPad C) ξ n=partialSum (categoryPad C) ζ n := by
      intro n
      unfold partialSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : k%4=3
      · simp [ξ,h]
      · simp [categoryPad,h]
    refine ⟨ξ,hξ,?_⟩
    have hsum : (fun n=>cesaro (fun k=>pairSeries δ k+categoryPad C k) ξ n) =
      (fun n=>cesaro (pairSeries δ) ε n+cesaro (categoryPad C) ζ n) := by
      funext n
      rw [cesaro_add_terms]
      simp only [cesaro,hpair',hpad']
    simpa only [hsum] using hpair.add hpad

end ErdosHanani1962
