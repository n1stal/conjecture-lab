module
public import EH1962P1Schedule

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

theorem scale_step_difference (p : P1Param) {j i : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ 9*j) :
    (p.M:ℝ)*(p.scale j i:ℝ)=(p.scale j (i-1):ℝ)-(p.scale j i:ℝ) := by
  have h : (p.scale j (i-1):ℝ)=(p.D:ℝ)*(p.scale j i:ℝ) := by
    exact_mod_cast p.scale_prev (j:=j) hi hij
  have hD : (p.D:ℝ)=(p.M:ℝ)+1 := by unfold D; push_cast; ring
  rw [h,hD]
  ring

private theorem scale_telescope_add (p : P1Param) (j i d : ℕ)
    (hd : i+d≤6*j) :
    (p.M:ℝ)*(∑ r ∈ Finset.Ioc i (i+d),(p.scale j r:ℝ)) =
      (p.scale j i:ℝ)-(p.scale j (i+d):ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : i+d≤6*j := by omega
    have hs : (p.M:ℝ)*(p.scale j (i+d+1):ℝ) =
        (p.scale j (i+d):ℝ)-(p.scale j (i+d+1):ℝ) := by
      simpa only [Nat.add_sub_cancel] using
        p.scale_step_difference (j:=j) (i:=i+d+1) (by omega) (by omega)
    rw [show i+(d+1)=i+d+1 by omega,
      Finset.sum_Ioc_succ_top (show i ≤ i+d by omega),mul_add,ih hle,hs]
    ring

theorem scale_telescope (p : P1Param) {j i k : ℕ} (hik : i≤k)
    (hk : k≤6*j) :
    (p.M:ℝ)*(∑ r ∈ Finset.Ioc i k,(p.scale j r:ℝ)) =
      (p.scale j i:ℝ)-(p.scale j k:ℝ) := by
  simpa only [Nat.add_sub_of_le hik] using
    p.scale_telescope_add j i (k-i) (by omega)

theorem group_mass_exact (p : P1Param) {j i k : ℕ} (hik : i≤k)
    (hk : k≤6*j) :
    (p.mult:ℝ)*(∑ r ∈ Finset.Ioc i k,(p.scale j r:ℝ)) =
      p.c0*((p.scale j i:ℝ)-(p.scale j k:ℝ)) := by
  rw [← p.scale_telescope hik hk,c0]
  have hM : (p.M:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt p.M_pos
  field_simp [hM]

/-- The entire unsigned spike mass after group i (or after startup for i=0). -/
theorem tail_mass_le (p : P1Param) {j i : ℕ} (hi : i≤6*j) :
    (p.mult:ℝ)*(∑ k ∈ Finset.Ioc i (6*j),(p.scale j k:ℝ)) ≤
      p.c0*(p.scale j i:ℝ) := by
  rw [p.group_mass_exact hi le_rfl]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (show (0:ℝ)≤(p.scale j (6*j):ℝ) by positivity)) p.c0_pos.le

theorem scale_mul_pow (p : P1Param) {j i l : ℕ} (h : i+l≤9*j) :
    p.scale j (i+l)*p.D^l=p.scale j i := by
  unfold scale
  rw [← pow_add]
  congr 1
  omega

theorem scale_ratio (p : P1Param) {j i l : ℕ} (h : i+l≤9*j) :
    (p.scale j (i+l):ℝ)=(p.scale j i:ℝ)/(p.D:ℝ)^l := by
  have hD : (0:ℝ)<(p.D:ℝ) := by exact_mod_cast p.D_pos
  apply (eq_div_iff (pow_ne_zero l (ne_of_gt hD))).2
  exact_mod_cast p.scale_mul_pow h

def forwardFactor (p : P1Param) (l : ℕ) : ℝ :=
  p.c0*(1-((p.D:ℝ)^l)⁻¹)

theorem next_mass_exact (p : P1Param) {j i l : ℕ} (h : i+l≤6*j) :
    (p.mult:ℝ)*(∑ r ∈ Finset.Ioc i (i+l),(p.scale j r:ℝ)) =
      p.forwardFactor l*(p.scale j i:ℝ) := by
  rw [p.group_mass_exact (by omega) h,p.scale_ratio (j:=j) (i:=i) (l:=l) (by omega),
    forwardFactor,div_eq_mul_inv]
  ring

theorem forwardFactor_tendsto (p : P1Param) :
    Tendsto p.forwardFactor atTop (𝓝 p.c0) := by
  have hD : (1:ℝ)<p.D := by exact_mod_cast p.D_one_lt
  have hp : Tendsto (fun l : ℕ => (p.D:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hD
  have hi : Tendsto (fun l : ℕ => ((p.D:ℝ)^l)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hp
  change Tendsto (fun l : ℕ => p.c0*(1-((p.D:ℝ)^l)⁻¹)) atTop (𝓝 p.c0)
  simpa only [sub_zero,mul_one] using
    (tendsto_const_nhds (x:=p.c0)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hi)

theorem exists_forwardFactor (p : P1Param) {C : ℝ} (hC : C<p.c0) :
    ∃ l : ℕ, 1≤l ∧ C<p.forwardFactor l ∧ C*(1+p.lam)<1+p.forwardFactor l := by
  let b := max C (C*(1+p.lam)-1)
  have hb : b<p.c0 := max_lt_iff.mpr ⟨hC,by linarith [p.startup_margin hC]⟩
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp p.forwardFactor_tendsto
    (p.c0-b) (sub_pos.mpr hb)
  let l := max N 1
  have hl := hN l (le_max_left _ _)
  rw [Real.dist_eq,abs_lt] at hl
  have h1 : C≤b := le_max_left _ _
  have h2 : C*(1+p.lam)-1≤b := le_max_right _ _
  exact ⟨l,le_max_right _ _,by linarith,by linarith⟩

/-- The exact focused gap–scale product summed over all focused groups. -/
theorem focused_gap_mass (p : P1Param) (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 j,(p.gap j i:ℝ)*(p.scale j i:ℝ)) = (p.center j:ℝ) := by
  have hc : (Finset.Icc 1 j).card=j := by rw [Nat.card_Icc]; omega
  calc
    _ = ∑ i ∈ Finset.Icc 1 j,(p.D:ℝ)^(12*j) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi1,hij⟩ := Finset.mem_Icc.mp hi
      exact_mod_cast p.gap_mul_scale hi1 hij
    _ = _ := by rw [Finset.sum_const,hc,nsmul_eq_mul,center]; push_cast; ring

end ErdosHanani1962.P1Param
