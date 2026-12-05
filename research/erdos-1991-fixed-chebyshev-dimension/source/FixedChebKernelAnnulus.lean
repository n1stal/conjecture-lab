module
public import FixedChebKernelCut

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Finset Set
open scoped BigOperators Classical

/-- Buffer in angular scale mapped to a physical chord, using an interior lower bound. -/
def shellK (c r θ t : ℝ) : ℝ :=
  band r (t-θ) * safeInv (c*r/2) (Real.cos t-Real.cos θ)

def lipConst (c : ℝ) : ℝ := 12/c^2+18/c

theorem shellK_zero {c r θ t : ℝ} (hr : 0<r) (h : 2*r≤|t-θ|) :
    shellK c r θ t=0 := by rw [shellK,band_zero_far hr h,zero_mul]

theorem shellK_abs {c r θ t : ℝ} (hc : 0<c) (hr : 0<r) :
    |shellK c r θ t| ≤ 6/(c*r) := by
  rw [shellK,abs_mul]
  have h := mul_le_mul (band_abs_le r (t-θ))
    (safeInv_abs (show 0<c*r/2 by positivity) (Real.cos t-Real.cos θ)) (abs_nonneg _) zero_le_one
  exact h.trans_eq (by ring)

theorem shellK_lip {c r : ℝ} (hc : 0<c) (hr : 0<r) (θ t s : ℝ) :
    |shellK c r θ t-shellK c r θ s| ≤ (lipConst c/r^2)*|t-s| := by
  let W := fun x => band r (x-θ)
  let V := fun x => safeInv (c*r/2) (Real.cos x-Real.cos θ)
  have he : shellK c r θ t-shellK c r θ s =
      W t*(V t-V s)+(W t-W s)*V s := by dsimp [shellK,W,V]; ring
  have hw : |W t-W s| ≤ 3*|t-s|/r := by
    simpa [W, sub_sub_sub_cancel_right] using band_lip hr (t-θ) (s-θ)
  have hchord := Real.abs_cos_sub_cos_le t s
  have hv : |V t - V s| ≤ 3*|t-s|/(c*r/2)^2 := by
    have h := safeInv_lip (show 0<c*r/2 by positivity)
      (Real.cos t-Real.cos θ) (Real.cos s-Real.cos θ)
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hchord (by norm_num)) (sq_nonneg _))
  have g : |W t| * |V t-V s| ≤ 1*(3*|t-s|/(c*r/2)^2) :=
    mul_le_mul (band_abs_le _ _) hv (abs_nonneg _) zero_le_one
  have h : |W t-W s| * |V s| ≤ (3*|t-s|/r)*(3/(c*r/2)) :=
    mul_le_mul hw (safeInv_abs (by positivity) _) (abs_nonneg _) (by positivity)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add g h).trans_eq (by dsimp [lipConst]; ring)

theorem interior_chord {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b<Real.pi) :
    ∃ c : ℝ, 0<c ∧ ∀ t∈Icc a b, ∀ θ∈Icc (0:ℝ) Real.pi,
      c*|t-θ| ≤ |Real.cos t-Real.cos θ| := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    Real.continuous_sin.continuousOn
  have hz' : 0<Real.sin z := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hz.1) (hz.2.trans_lt hb)
  refine ⟨Real.sin z/Real.pi,by positivity,?_⟩
  intro t ht θ hθ
  have hc:=cheb_chord_lower hθ.1 hθ.2 (ha.trans_le ht.1).le (ht.2.trans hb.le)
  rw [abs_sub_comm θ t,abs_sub_comm (Real.cos θ) (Real.cos t)] at hc
  have hzt : Real.sin z ≤ Real.sin t := hmin ht
  change Real.sin z/Real.pi*|t-θ| ≤ _
  calc
    _ = (Real.sin z*|t-θ|)/Real.pi := by ring
    _ ≤ (Real.sin t*|t-θ|)/Real.pi :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzt (abs_nonneg _)) Real.pi_pos.le
    _ ≤ _ := hc

theorem rad_pos (k j : ℕ) : 0<rad k j := by unfold rad; positivity

theorem rad_succ (k j : ℕ) : rad k (j+1)/2=rad k j := by
  unfold rad
  rw [pow_succ]
  ring

theorem rad_self (k : ℕ) : rad k k = Real.pi := by
  unfold rad
  field_simp

def active (n k j : ℕ) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => |t-chebAngle i| < 2*rad k j)

theorem active_card {n k j : ℕ} (hN : 2^k≤n) (hn : n<2*2^k) (t : ℝ) :
    (active n k j t).card ≤ 17*2^j := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<2^k) hN)
  have hN' : (n:ℝ)<2*(2:ℝ)^k := by exact_mod_cast hn
  have hP : 0<(2:ℝ)^k := by positivity
  have hsub : active n k j t ⊆ (Finset.univ : Finset (Fin n)).filter
      (fun i => |t-chebAngle i|<Real.pi*((4*2^j:ℕ):ℝ)/(n:ℝ)) := by
    intro i hi
    have hm := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hm ?_⟩
    push_cast
    dsimp [rad]
    calc
      2*(Real.pi*(2:ℝ)^j/(2:ℝ)^k) =
        (Real.pi*(4*(2:ℝ)^j))/(2*(2:ℝ)^k) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hnR hN'.le
  have hcard := (Finset.card_le_card hsub).trans (cheb_near_count (n:=n) (k:=4*2^j) t)
  have hj : 0<(2:ℕ)^j := by positivity
  omega

theorem active_card_scale {n k j : ℕ} (hN : 2^k≤n) (hn : n<2*2^k) (t : ℝ) :
    ((active n k j t).card:ℝ) ≤ 17*(n:ℝ)*rad k j := by
  have hc : ((active n k j t).card:ℝ) ≤ 17*(2:ℝ)^j := by
    exact_mod_cast active_card hN hn t
  have hNR : (2:ℝ)^k ≤ n := by exact_mod_cast hN
  have hNpos : 0<(2:ℝ)^k := by positivity
  have hπ : 1≤Real.pi := by linarith [Real.two_le_pi]
  have hscale : (2:ℝ)^j ≤ (n:ℝ)*rad k j := by
    dsimp [rad]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hNpos).2
    calc
      (2:ℝ)^j*2^k ≤ (n:ℝ)*(2:ℝ)^j := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hNR (show 0≤(2:ℝ)^j by positivity)
      _ ≤ (n:ℝ)*(Real.pi*2^j) := mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_right hπ (show 0≤(2:ℝ)^j by positivity))
        (by positivity)
  exact hc.trans (by nlinarith)

end Erdos1991Cesaro.FixedCheb
