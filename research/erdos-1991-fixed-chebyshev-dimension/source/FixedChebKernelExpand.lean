module
public import FixedChebKernelAnnulus
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Finset Set
open scoped BigOperators Classical

def shellCoef (u : Data) (n : ℕ) (i : Fin n) : ℝ := u n i * derivWeight i
def actualH (u : Data) (c : ℝ) (k j n : ℕ) (t : ℝ) : ℝ :=
  ∑ i, shellCoef u n i * shellK c (rad k j) (chebAngle i) t
def actualNear (u : Data) (k n : ℕ) (t : ℝ) : ℝ :=
  ∑ i, (win (rad k 0) (t-chebAngle i))*u n i*(cardPoly (chebRow n) i).eval (Real.cos t)

theorem shellCoef_abs (u : Data) (hu : BoundedData u) {n : ℕ} (i : Fin n) :
    |shellCoef u n i|≤1/(n:ℝ) := by
  rw [shellCoef,abs_mul]
  simpa only [one_mul] using mul_le_mul (hu n i) (derivWeight_abs_le i) (abs_nonneg _) zero_le_one

theorem win_telescope (k m : ℕ) (x : ℝ) :
    win (rad k 0) x + ∑ j ∈ Finset.Icc 1 m, band (rad k j) x = win (rad k m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (show 1≤m+1 by omega),←add_assoc,ih,band,rad_succ]
    ring

private theorem masked_cardinal (c r : ℝ) (hc : 0<c) (hr : 0<r) {n : ℕ} (i : Fin n) (t : ℝ)
    (hch : c*|t-chebAngle i|≤|Real.cos t-Real.cos (chebAngle i)|) :
    band r (t-chebAngle i)*(cardPoly (chebRow n) i).eval (Real.cos t) =
       Real.cos ((n:ℝ)*t)*(derivWeight i * shellK c r (chebAngle i) t) := by
  by_cases hz : band r (t-chebAngle i)=0
  · simp [shellK,hz]
  have hfar : r/2 < |t-chebAngle i| :=
    lt_of_not_ge (fun h => hz (band_zero_near hr h))
  have hdb : c*r/2 ≤ |Real.cos t-Real.cos (chebAngle i)| := by
    calc c*r/2 = c*(r/2) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hfar.le hc.le).trans hch
  have hn : Real.cos t ≠ node (chebRow n) i := by
    rw [chebRow_node]
    exact sub_ne_zero.mp (abs_pos.mp ((show 0<c*r/2 by positivity).trans_le hdb))
  rw [signed_cardinal i hn,shellK,safeInv_eq (by positivity) hdb,chebRow_node]
  ring

theorem actual_expansion (u : Data) {a b c : ℝ} (hc : 0<c)
    (ha : 0≤a) (hb : b≤Real.pi)
    (hch : ∀ t∈Icc a b, ∀ θ∈Icc (0:ℝ) Real.pi,
      c*|t-θ|≤|Real.cos t-Real.cos θ|) (k n : ℕ) {t : ℝ} (ht : t∈Icc a b) :
    rowEval u n t = actualNear u k n t + ∑ j ∈ Finset.Icc 1 k,
      Real.cos ((n:ℝ)*t)*actualH u c k j n t := by
  let V := fun i : Fin n => (cardPoly (chebRow n) i).eval (Real.cos t)
  have he (i : Fin n) : u n i * V i =
      win (rad k 0) (t-chebAngle i) * u n i * V i +
      ∑ j∈Finset.Icc 1 k,Real.cos ((n:ℝ)*t) *
        (shellCoef u n i*shellK c (rad k j) (chebAngle i) t) := by
    have d : |t-chebAngle i|≤Real.pi := abs_le.mpr
      ⟨by linarith [chebAngle_lt_pi i, ht.1],by linarith [chebAngle_pos i,ht.2]⟩
    have part:=win_telescope k k (t-chebAngle i)
    rw [rad_self,win_one Real.pi_pos d] at part
    calc
      _ = (win (rad k 0) (t-chebAngle i) + ∑ j ∈ Finset.Icc 1 k, band (rad k j) (t-chebAngle i))*(u n i*V i) := by rw [part,one_mul]
      _ = _ := by
        rw [add_mul,Finset.sum_mul]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro j _
          have g:=masked_cardinal c (rad k j) hc (rad_pos _ _) i t
            (hch t ht (chebAngle i) ⟨(chebAngle_pos i).le,(chebAngle_lt_pi i).le⟩)
          change band _ _ * (u n i * (cardPoly (chebRow n) i).eval (Real.cos t)) = _
          dsimp [shellCoef]
          linear_combination u n i * g
  unfold rowEval actualNear actualH
  change (∑ i, u n i*V i) = _
  simp_rw [he,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- An elementary support-cardinality estimate for a finite sum. -/
theorem sum_abs_support {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι→ℝ) (T : Finset ι)
    (A : ℝ) (hz : ∀ i, i∉T → g i=0) (hb : ∀ i∈T, |g i|≤A) :
    |∑ i, g i| ≤ (T.card:ℝ)*A := by
  have eq : ∑ i ∈ T, g i = ∑ i, g i :=
    Finset.sum_subset (Finset.subset_univ T) (fun i _ h => hz i h)
  rw [←eq]
  calc
    _ ≤ ∑ i∈T, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈T, A := Finset.sum_le_sum hb
    _ = _ := by simp

theorem actualNear_abs (u : Data) (hu : BoundedData u) {k n : ℕ}
    (hN : 2^k≤n) (hn : n<2*2^k) {t : ℝ} (ht : t∈Icc (0:ℝ) Real.pi) :
    |actualNear u k n t| ≤ 17*Real.pi := by
  let T:=active n k 0 t
  unfold actualNear
  apply (sum_abs_support _ T Real.pi ?_ ?_).trans
  · apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast (show T.card≤17 by simpa [T] using active_card (j:=0) hN hn t)
  · intro i hi
    have h : ¬|t-chebAngle i| < 2*rad k 0 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [win_zero (rad_pos k 0) (le_of_not_gt h)]
  · intro i _
    rw [abs_mul,abs_mul,abs_of_nonneg (win_mem _ _).1]
    have h1 : win (rad k 0) (t-chebAngle i) * |u n i| ≤1 :=
      (mul_le_mul (win_mem _ _).2 (hu n i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [one_mul] using mul_le_mul h1 (cheb_weight_bound i ht.1 ht.2)
      (abs_nonneg _) zero_le_one

end Erdos1991Cesaro.FixedCheb
