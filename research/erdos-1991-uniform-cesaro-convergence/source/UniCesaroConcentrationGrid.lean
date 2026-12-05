module
public import UniCesaroPerturbHarmonic
public import UniCesaroBase
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 400000

/-- The actual midpoint-pool reciprocal denominator appearing in
the individual coefficient bounds. -/
def gridKernel (N : ℕ) {M : ℕ} (θ : ℝ) (b : Fin M) : ℝ :=
  1/(1+(N:ℝ)*|θ-chebAngle b|)

theorem gridKernel_nonneg (N : ℕ) {M : ℕ} (θ : ℝ) (b : Fin M) :
    0 ≤ gridKernel N θ b := by unfold gridKernel; positivity

theorem gridKernel_pos (N : ℕ) {M : ℕ} (θ : ℝ) (b : Fin M) :
    0 < gridKernel N θ b := by unfold gridKernel; positivity

/-- Two exact rank injections on either side of the observation angle.
The finite harmonic estimate applies independently to both sides. -/
theorem gridKernel_sum_raw {N M : ℕ} (hN : 0<N) (hNM:N≤M)
    {θ : ℝ} (hθ : θ∈Set.Icc 0 Real.pi) :
    (∑ b : Fin M, gridKernel N θ b) ≤ 4*((M:ℝ)/(N:ℝ))*reciprocalRange M := by
  classical
  have hM : 0<M := hN.trans_le hNM
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hnm : (N:ℝ)≤(M:ℝ) := by exact_mod_cast hNM
  let u := θ*(M:ℝ)/Real.pi
  have hu0 : 0≤u := by dsimp [u]; exact div_nonneg (mul_nonneg hθ.1 hm.le) Real.pi_pos.le
  have huM : u≤(M:ℝ) := by
    dsimp [u]
    apply (div_le_iff₀ Real.pi_pos).2
    nlinarith [mul_le_mul_of_nonneg_right hθ.2 hm.le]
  let q : ℕ := ⌊u⌋₊
  have hq : q≤M := Nat.floor_le_of_le huM
  have hqL : (q:ℝ)≤u := Nat.floor_le hu0
  have hqU : u<(q:ℝ)+1 := Nat.lt_floor_add_one u
  let L : Finset (Fin M) := Finset.univ.filter (fun b=>b.val<q)
  let R : Finset (Fin M) := Finset.univ.filter (fun b=>q≤b.val)
  let l : Fin M→ℕ := fun b=>q-1-b.val
  let r : Fin M→ℕ := fun b=>b.val-q
  have hL (b : Fin M) (hb : b∈L) : b.val<q := (Finset.mem_filter.mp hb).2
  have hR (b : Fin M) (hb : b∈R) : q≤b.val := (Finset.mem_filter.mp hb).2
  have hl (b : Fin M) (hb : b∈L) : (l b:ℝ)+1=(q:ℝ)-(b.val:ℝ) := by
    have h := hL b hb
    have he : l b+1+b.val=q := by dsimp [l]; omega
    have hc : (l b:ℝ)+1+(b.val:ℝ)=q := by exact_mod_cast he
    linarith
  have hr (b : Fin M) (hb : b∈R) : (r b:ℝ)=(b.val:ℝ)-(q:ℝ) := by
    have h := hR b hb
    simp only [r,Nat.cast_sub h]
  have he (b : Fin M) : θ-chebAngle b =
      (Real.pi/(M:ℝ))*(u-(b.val:ℝ)-1/2) := by
    unfold chebAngle u
    field_simp [hm.ne',Real.pi_ne_zero]
    ring
  have hleft (b : Fin M) (hb : b∈L) :
      (l b:ℝ) ≤ (M:ℝ)*|θ-chebAngle b| := by
    have h := hl b hb
    have hd : (l b:ℝ) ≤ u-(b.val:ℝ)-1/2 := by linarith
    have hnon : 0≤u-(b.val:ℝ)-1/2 := (Nat.cast_nonneg _).trans hd
    rw [he,abs_mul,abs_of_pos (div_pos Real.pi_pos hm),abs_of_nonneg hnon]
    have hh : (M:ℝ)*(Real.pi/(M:ℝ)*(u-(b.val:ℝ)-1/2)) =
        Real.pi*(u-(b.val:ℝ)-1/2) := by field_simp [hm.ne']
    rw [hh]
    have hpi : 1≤Real.pi := by linarith [Real.pi_gt_three]
    exact hd.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hnon)
  have hright (b : Fin M) (hb : b∈R) :
      (r b:ℝ)-1/2 ≤ (M:ℝ)*|θ-chebAngle b| := by
    have h := hr b hb
    rw [he,abs_mul,abs_of_pos (div_pos Real.pi_pos hm)]
    have hh : (M:ℝ)*(Real.pi/(M:ℝ)*|u-(b.val:ℝ)-1/2|) =
        Real.pi*|u-(b.val:ℝ)-1/2| := by field_simp [hm.ne']
    rw [hh]
    have hd : (r b:ℝ)-1/2 ≤ |u-(b.val:ℝ)-1/2| :=
      (show (r b:ℝ)-1/2 ≤ -(u-(b.val:ℝ)-1/2) by linarith).trans (neg_le_abs _)
    have hpi : 1≤Real.pi := by linarith [Real.pi_gt_three]
    have hmul := mul_le_mul_of_nonneg_right hpi (abs_nonneg (u-(b.val:ℝ)-1/2))
    exact hd.trans (by simpa only [one_mul] using hmul)
  have hterm (b : Fin M) (k : ℕ)
      (hk : (k:ℝ)-1/2 ≤ (M:ℝ)*|θ-chebAngle b|) :
      gridKernel N θ b ≤ (2*((M:ℝ)/(N:ℝ)))*(1/((k:ℝ)+1)) := by
    have hp : 0 < 1+(N:ℝ)*|θ-chebAngle b| := by positivity
    have hkp : 0 < (k:ℝ)+1 := by positivity
    have hle : (N:ℝ)*((k:ℝ)+1) ≤
        2*(M:ℝ)*(1+(N:ℝ)*|θ-chebAngle b|) := by
      have hk' := mul_le_mul_of_nonneg_left hk hn.le
      have hd : 0≤(M:ℝ)*(N:ℝ)*|θ-chebAngle b| := by positivity
      nlinarith
    unfold gridKernel
    rw [show 2*((M:ℝ)/(N:ℝ))*(1/((k:ℝ)+1))=
        (2*(M:ℝ))/((N:ℝ)*((k:ℝ)+1)) by field_simp [hn.ne',hkp.ne']; try ring]
    exact (div_le_div_iff₀ hp (mul_pos hn hkp)).2 (by simpa [mul_comm,mul_left_comm,mul_assoc] using hle)
  have hLbound : ∀ b∈L,l b<M := by
    intro b hb
    have hb' := hL b hb
    dsimp [l]
    omega
  have hRbound : ∀ b∈R,r b<M := by
    intro b _
    have hb := b.isLt
    dsimp [r]
    omega
  have hLinj : Set.InjOn l (↑L : Set (Fin M)) := by
    intro b hb c hc hh
    have hb' := hL b hb
    have hc' := hL c hc
    apply Fin.ext
    change q-1-b.val=q-1-c.val at hh
    omega
  have hRinj : Set.InjOn r (↑R : Set (Fin M)) := by
    intro b hb c hc hh
    have hb' := hR b hb
    have hc' := hR c hc
    apply Fin.ext
    change b.val-q=c.val-q at hh
    omega
  have hsumL : (∑ b∈L,gridKernel N θ b) ≤
      2*((M:ℝ)/(N:ℝ))*reciprocalRange M := by
    calc
      _ ≤ ∑ b∈L, (2*((M:ℝ)/(N:ℝ)))*(1/((l b:ℝ)+1)) :=
        Finset.sum_le_sum (fun b hb=>hterm b (l b) (by linarith [hleft b hb]))
      _ = 2*((M:ℝ)/(N:ℝ))*(∑ b∈L,1/((l b:ℝ)+1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_index_le L l hLbound hLinj) (by positivity)
  have hsumR : (∑ b∈R,gridKernel N θ b) ≤
      2*((M:ℝ)/(N:ℝ))*reciprocalRange M := by
    calc
      _ ≤ ∑ b∈R, (2*((M:ℝ)/(N:ℝ)))*(1/((r b:ℝ)+1)) :=
        Finset.sum_le_sum (fun b hb=>hterm b (r b) (hright b hb))
      _ = 2*((M:ℝ)/(N:ℝ))*(∑ b∈R,1/((r b:ℝ)+1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_index_le R r hRbound hRinj) (by positivity)
  have hd : Disjoint L R := Finset.disjoint_left.mpr (fun b h₁ h₂=> (not_le_of_gt (hL b h₁)) (hR b h₂))
  have hu : L∪R=Finset.univ := by
    ext b
    simp [L,R,lt_or_ge]
  rw [←hu,Finset.sum_union hd]
  linarith

theorem gridKernel_sum_bound {N M : ℕ} (hN : 0<N) (hNM:N≤M)
    (hM : (M:ℝ)≤2*(N:ℝ)^(9/8:ℝ))
    {θ : ℝ} (hθ : θ∈Set.Icc 0 Real.pi) :
    (∑ b : Fin M, gridKernel N θ b) ≤ 400*(N:ℝ)^(1/4:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  have hm : 0<M := hN.trans_le hNM
  have h8 : 1≤(N:ℝ)^(1/8:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hmratio : (M:ℝ)/(N:ℝ) ≤ 2*(N:ℝ)^(1/8:ℝ) := by
    apply (div_le_iff₀ hn).2
    have he : (N:ℝ)^(9/8:ℝ)=(N:ℝ)^(1/8:ℝ)*(N:ℝ) := by
      rw [show (9/8:ℝ)=1/8+1 by norm_num,Real.rpow_add hn,Real.rpow_one]
    rw [he] at hM
    simpa [mul_assoc] using hM
  have hm2 : (M:ℝ)≤2*(N:ℝ)^2 := hM.trans (mul_le_mul_of_nonneg_left
    (by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
  have hr : (M:ℝ)^(1/16:ℝ) ≤ 3*(N:ℝ)^(1/8:ℝ) := by
    calc
      _ ≤ (3*(N:ℝ)^2)^(1/16:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by nlinarith) (by norm_num)
      _ = (3:ℝ)^(1/16:ℝ)*(N:ℝ)^(1/8:ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (by positivity),←Real.rpow_natCast,←Real.rpow_mul hn.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (by norm_num : (1/16:ℝ)≤1)) (by positivity)
  have hh : reciprocalRange M ≤ 49*(N:ℝ)^(1/8:ℝ) := by
    have hlog := (Real.log_le_rpow_div (Nat.cast_nonneg M) (by norm_num : (0:ℝ)<1/16))
    nlinarith [reciprocalRange_bound hm]
  have he : (N:ℝ)^(1/8:ℝ)*(N:ℝ)^(1/8:ℝ)=(N:ℝ)^(1/4:ℝ) := by
    rw [←Real.rpow_add hn]; norm_num
  calc
    _ ≤ 4*((M:ℝ)/(N:ℝ))*reciprocalRange M := gridKernel_sum_raw hN hNM hθ
    _ ≤ 4*(2*(N:ℝ)^(1/8:ℝ))*(49*(N:ℝ)^(1/8:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmratio (by norm_num)) hh
        (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)
    _ ≤ _ := by
      rw [show 4*(2*(N:ℝ)^(1/8:ℝ))*(49*(N:ℝ)^(1/8:ℝ))=
        392*((N:ℝ)^(1/8:ℝ)*(N:ℝ)^(1/8:ℝ)) by ring,he]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hn.le _)

end Erdos1991Cesaro.Uniform
