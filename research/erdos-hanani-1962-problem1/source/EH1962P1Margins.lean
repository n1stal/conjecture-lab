module
public import EH1962P1Endpoint

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

theorem fillerCount_le_pad (p : P1Param) (j : ℕ) : p.fillerCount j ≤ p.pad j := by
  have hj : j≤p.D^j := (Nat.lt_pow_self p.D_one_lt).le
  calc
    _ ≤ j*p.D^(4*j) := p.fillerCount_le j
    _ ≤ p.D^j*p.D^(4*j) := Nat.mul_le_mul_right _ hj
    _ = p.D^(5*j) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right p.D_pos (by omega)

theorem pad_le_scale_max (p : P1Param) (j : ℕ) : p.pad j ≤ p.D^(9*j) := by
  unfold pad
  exact Nat.pow_le_pow_right p.D_pos (by omega)

theorem Dpow_eventual_gt (p : P1Param) (b : ℝ) :
    ∀ᶠ j : ℕ in atTop, b<(p.D:ℝ)^j := by
  have hd : (1:ℝ)<p.D := by exact_mod_cast p.D_one_lt
  have ht : Tendsto (fun j : ℕ => (p.D:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hd
  filter_upwards [(tendsto_atTop.mp ht) (b+1)] with j hj
  linarith

/-- Uniformly over all focused groups, both endpoint budgets and all
filler errors are smaller than any fixed positive fraction of its scale. -/
theorem eventually_margin (p : P1Param) (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ j : ℕ in atTop, 1≤j ∧ ∀ i≤j,
      4*(p.pad j:ℝ)+(p.fillerCount j:ℝ) < τ*(p.scale j i:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,p.Dpow_eventual_gt (5/τ)] with j hj hbig
  refine ⟨hj,?_⟩
  intro i hi
  have hp : (0:ℝ)<(p.pad j:ℝ) := by exact_mod_cast p.pad_pos j
  have hf : (p.fillerCount j:ℝ)≤(p.pad j:ℝ) := by exact_mod_cast p.fillerCount_le_pad j
  have hs : (p.D:ℝ)^(8*j)≤(p.scale j i:ℝ) := by exact_mod_cast p.scale_focus_ge hi
  have hmul : 5<τ*(p.D:ℝ)^j := by
    have h := (div_lt_iff₀ hτ).mp hbig
    linarith
  have hre : (p.D:ℝ)^(8*j)=(p.pad j:ℝ)*(p.D:ℝ)^j := by
    unfold pad
    push_cast
    rw [← pow_add]
    congr 1
    omega
  rw [hre] at hs
  calc
    _ ≤ 5*(p.pad j:ℝ) := by linarith
    _ < (τ*(p.D:ℝ)^j)*(p.pad j:ℝ) := mul_lt_mul_of_pos_right hmul hp
    _ = τ*((p.pad j:ℝ)*(p.D:ℝ)^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hτ.le

theorem eventually_group_cost_le (p : P1Param) (K τ : ℝ) (_hK : 0≤K) (hτ : 0<τ) :
    ∀ᶠ j : ℕ in atTop, K*(j:ℝ)*(p.D:ℝ)^(9*j) ≤ τ*(p.center j:ℝ) := by
  filter_upwards [p.Dpow_eventual_gt (K/τ)] with j hj
  have hD : (1:ℝ)≤p.D := by exact_mod_cast p.D_one_lt.le
  have hd : (p.D:ℝ)^j≤(p.D:ℝ)^(3*j) :=
    pow_le_pow_right₀ hD (by omega)
  have hmul : K≤τ*(p.D:ℝ)^(3*j) := by
    have h := (div_lt_iff₀ hτ).mp (hj.trans_le hd)
    linarith
  have hnonneg : (0:ℝ)≤(j:ℝ)*(p.D:ℝ)^(9*j) := by positivity
  have hre : (p.center j:ℝ)=(j:ℝ)*(p.D:ℝ)^(9*j)*(p.D:ℝ)^(3*j) := by
    unfold center
    push_cast
    rw [show 12*j=9*j+3*j by omega,pow_add,mul_assoc]
  rw [hre]
  calc
    _ = K*((j:ℝ)*(p.D:ℝ)^(9*j)) := by ring
    _ ≤ (τ*(p.D:ℝ)^(3*j))*((j:ℝ)*(p.D:ℝ)^(9*j)) :=
      mul_le_mul_of_nonneg_right hmul hnonneg
    _ = _ := by ring

end ErdosHanani1962.P1Param

