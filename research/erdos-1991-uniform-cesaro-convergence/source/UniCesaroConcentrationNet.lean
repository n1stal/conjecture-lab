module
public import UniCesaroDCT
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 400000

def angleNet (N : ℕ) (j : Fin (N^6+1)) : ℝ :=
  (j.val:ℝ)*Real.pi/(N:ℝ)^6

theorem angleNet_mem {N : ℕ} (hN : 0<N) (j : Fin (N^6+1)) :
    angleNet N j∈Set.Icc 0 Real.pi := by
  have hn : 0<(N:ℝ)^6 := pow_pos (by exact_mod_cast hN) _
  have hj : (j.val:ℝ)≤(N:ℝ)^6 := by exact_mod_cast (show j.val≤N^6 by omega)
  refine ⟨by unfold angleNet; positivity,?_⟩
  unfold angleNet
  exact (div_le_iff₀ hn).2 (by nlinarith [mul_le_mul_of_nonneg_right hj Real.pi_pos.le])

theorem angleNet_cover {N : ℕ} (hN : 0<N) {θ : ℝ} (hθ : θ∈Set.Icc 0 Real.pi) :
    ∃ j : Fin (N^6+1), |θ-angleNet N j| ≤ Real.pi/(N:ℝ)^6 := by
  have hn : 0<(N:ℝ)^6 := pow_pos (by exact_mod_cast hN) _
  let u := θ*(N:ℝ)^6/Real.pi
  have hu0 : 0≤u := by dsimp [u]; exact div_nonneg (mul_nonneg hθ.1 hn.le) Real.pi_pos.le
  have hu : u≤((N^6:ℕ):ℝ) := by
    push_cast
    dsimp [u]
    exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith [mul_le_mul_of_nonneg_right hθ.2 hn.le])
  let j : Fin (N^6+1) := ⟨⌊u⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le hu)⟩
  have hj0 : (j.val:ℝ)≤u := Nat.floor_le hu0
  have hj1 : u<(j.val:ℝ)+1 := Nat.lt_floor_add_one u
  have he : θ-angleNet N j = (u-(j.val:ℝ))*(Real.pi/(N:ℝ)^6) := by
    unfold angleNet u
    field_simp [hn.ne',Real.pi_ne_zero]
  refine ⟨j,?_⟩
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hj0),abs_of_pos (div_pos Real.pi_pos hn)]
  exact (mul_le_mul_of_nonneg_right (show u-(j.val:ℝ)≤1 by linarith) (by positivity)).trans_eq (one_mul _)

/-- A finite cosine expansion gives an elementary angular Lipschitz
bound for a polynomial of bounded degree. No analytic derivative
or maximum modulus estimate is needed for the net extension. -/
theorem angular_poly_lipschitz {d:ℕ} {p:ℝ[X]} (hd:p.natDegree<d)
    {B:ℝ} (hB:0≤B) (hb:∀θ∈Set.Icc (0:ℝ) Real.pi, |p.eval (Real.cos θ)|≤B)
    (θ φ : ℝ) :
    |p.eval (Real.cos θ)-p.eval (Real.cos φ)| ≤ 2*B*(d:ℝ)^2*|θ-φ| := by
  have hd0 : 0<d := Nat.zero_lt_of_lt hd
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd0
  obtain ⟨c,hc⟩:=cheb_expansion p hd
  have hrepr (t:ℝ) : p.eval (Real.cos t)=∑ k : Fin d,c k*Real.cos ((k.val:ℝ)*t) := by
    rw [hc,Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul,chebPoly_eval_cos]
  have hcoef (k:Fin d) : |c k|≤2*B := by
    apply dct_coeff_bound c k hB
    intro j
    change |∑ r:Fin d,c r*Real.cos ((r.val:ℝ)*chebAngle j)|≤B
    rw [←hrepr]
    exact hb _ ⟨(chebAngle_pos j).le,(chebAngle_lt_pi j).le⟩
  simp_rw [hrepr]
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k:Fin d,|c k*Real.cos ((k.val:ℝ)*θ)-c k*Real.cos ((k.val:ℝ)*φ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k:Fin d,2*B*(d:ℝ)*|θ-φ| := by
      apply Finset.sum_le_sum
      intro k _
      rw [←mul_sub,abs_mul]
      have h := Real.abs_cos_sub_cos_le ((k.val:ℝ)*θ) ((k.val:ℝ)*φ)
      have he : (k.val:ℝ)*θ-(k.val:ℝ)*φ=(k.val:ℝ)*(θ-φ) := by ring
      rw [he,abs_mul,abs_of_nonneg (show (0:ℝ)≤(k.val:ℝ) by positivity)] at h
      have hk : (k.val:ℝ)≤(d:ℝ) := by exact_mod_cast k.isLt.le
      exact (mul_le_mul (hcoef k) (h.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by simp; ring

end Erdos1991Cesaro.Uniform
