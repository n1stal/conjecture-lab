module
public import FixedChebKernelBase
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Polynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical Polynomial
set_option maxHeartbeats 600000

def cosPoint (t : ℝ) : Domain := ⟨Real.cos t, Real.cos_mem_Icc _⟩

/-- Genuine signed arithmetic mean over the rows with orders 1,...,M. -/
def fixedMean (M : ℕ) (f : C(Domain, ℝ)) (x : Domain) : ℝ :=
  (∑ q ∈ range M, interpEval (chebRow (q+1)) f x) / (M:ℝ)

private def errs (f : C(Domain,ℝ)) (k : ℕ) : Set ℝ :=
  {z | ∃ p : ℝ[X], p.natDegree < 2^k ∧ z = ‖f-polyFn p‖}

private theorem errs_nemp (f : C(Domain,ℝ)) (k : ℕ) : (errs f k).Nonempty :=
  ⟨‖f-polyFn 0‖, 0, by simp, rfl⟩

private theorem errs_bdd (f : C(Domain,ℝ)) (k : ℕ) : BddBelow (errs f k) := by
  refine ⟨0, ?_⟩
  rintro z ⟨p,hp,rfl⟩
  exact norm_nonneg _

theorem dyadic_approx (f : C(Domain,ℝ)) :
    ∃ p : ℕ → ℝ[X], (∀ k, (p k).natDegree < 2^k) ∧
      Tendsto (fun k => ‖f-polyFn (p k)‖) atTop (𝓝 0) := by
  have chooseK (k : ℕ) : ∃ p : ℝ[X], p.natDegree < 2^k ∧
      ‖f-polyFn p‖ < sInf (errs f k) + 1/((k:ℝ)+1) := by
    obtain ⟨z,⟨p,hp,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (errs_nemp f k)
      (show sInf (errs f k) < sInf (errs f k) + 1/((k:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨p,hp,hz⟩
  choose p hp hopt using chooseK
  refine ⟨p,hp,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨q,hq⟩ := exists_poly_near f (ε/2) (by linarith)
  obtain ⟨k₀,hk₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (ε/2) (by linarith)
  refine ⟨max q.natDegree k₀, ?_⟩
  intro k hk
  have hdeg : q.natDegree < 2^k :=
    ((le_max_left _ _).trans hk).trans_lt k.lt_two_pow_self
  have hi := csInf_le (errs_bdd f k)
    (show ‖f-polyFn q‖ ∈ errs f k from ⟨q,hdeg,rfl⟩)
  have he := hk₀ k ((le_max_right _ _).trans hk)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  linarith [hopt k]

/-- Normalize by the block's error plus a positive null sequence, avoiding all divisions by zero. -/
def scale (f : C(Domain,ℝ)) (p : ℕ → ℝ[X]) (k : ℕ) : ℝ :=
  ‖f-polyFn (p k)‖ + 1/((k:ℝ)+1)

theorem scale_pos (f : C(Domain,ℝ)) (p : ℕ → ℝ[X]) (k : ℕ) :
    0 < scale f p k := by unfold scale; positivity

theorem scale_lim (f : C(Domain,ℝ)) (p : ℕ → ℝ[X])
    (h : Tendsto (fun k=>‖f-polyFn (p k)‖) atTop (𝓝 0)) :
    Tendsto (scale f p) atTop (𝓝 0) := by
  change Tendsto (fun k => ‖f-polyFn (p k)‖ + 1 / ((k:ℝ)+1)) atTop (𝓝 0)
  simpa only [zero_add] using h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

private theorem diff_le_scale (f : C(Domain,ℝ)) (p : ℕ → ℝ[X]) (k : ℕ) (x : Domain) :
    |f x - polyFn (p k) x| ≤ scale f p k := by
  have h : |f x - polyFn (p k) x| ≤ ‖f-polyFn (p k)‖ := by
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (f-polyFn (p k)) x
  exact h.trans (le_add_of_nonneg_right (by positivity))

def normData (f : C(Domain,ℝ)) (p : ℕ → ℝ[X]) : Data := fun n i =>
  (f (chebRow n i) - polyFn (p (Nat.log 2 n)) (chebRow n i)) /
    scale f p (Nat.log 2 n)

theorem normData_bounded (f : C(Domain,ℝ)) (p : ℕ → ℝ[X]) : BoundedData (normData f p) := by
  intro n i
  simp only [normData,abs_div,abs_of_pos (scale_pos f p _)]
  exact (div_le_one (scale_pos f p _)).2 (diff_le_scale _ _ _ _)

private theorem data_reproduce (f : C(Domain,ℝ)) (p : ℕ → ℝ[X])
    (hp : ∀ k,(p k).natDegree < 2^k) {k n : ℕ} (h₁ : 2^k ≤ n) (h₂ : n < 2^(k+1)) (t : ℝ) :
    interpEval (chebRow n) f (cosPoint t) - f (cosPoint t) =
      scale f p k * rowEval (normData f p) n t +
      (polyFn (p k) (cosPoint t) - f (cosPoint t)) := by
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂
  have he : scale f p k * rowEval (normData f p) n t =
      interpEval (chebRow n) (fun x => f x - polyFn (p k) x) (cosPoint t) := by
    unfold rowEval interpEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [normData,hlog,cosPoint]
    field_simp [(scale_pos f p k).ne'] <;> ring
  rw [he,interpEval_sub,interpEval_exact _ _ ((hp k).trans_le h₁)]
  ring

theorem error_block (f : C(Domain,ℝ)) (p : ℕ → ℝ[X])
    (hp : ∀ k,(p k).natDegree < 2^k) (t : ℝ) (C : ℝ)
    (hb : ∀ k r : ℕ, r ≤ 2^k →
      |pref (2^k) r (fun n=>rowEval (normData f p) n t)| ≤ C)
    (k r : ℕ) (hr : r ≤ 2^k) :
    |∑ q ∈ range r, (interpEval (chebRow (2^k+q)) f (cosPoint t)-f (cosPoint t))| ≤
      ((2:ℝ)^k)*((C+1)*scale f p k) := by
  have hN : 0 < (2:ℝ)^k := by positivity
  have hB := hb k r hr
  simp only [pref,Nat.cast_pow,Nat.cast_ofNat,abs_div,abs_of_pos hN] at hB
  have hB' := (div_le_iff₀ hN).mp hB
  let d := polyFn (p k) (cosPoint t)-f (cosPoint t)
  have hd : |d| ≤ scale f p k := by
    dsimp [d]; rw [abs_sub_comm]; exact diff_le_scale _ _ _ _
  have hid : (∑ q ∈ range r, (interpEval (chebRow (2^k+q)) f (cosPoint t)-f (cosPoint t))) =
      scale f p k * (∑ q ∈ range r, rowEval (normData f p) (2^k+q) t) + (r:ℝ)*d := by
    rw [Finset.mul_sum, ← show (∑ _q ∈ range r, d) = (r:ℝ)*d by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    apply data_reproduce f p hp (by omega)
    rw [pow_succ]; have := Finset.mem_range.mp hq; omega
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (scale_pos f p k),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r)]
  have hR : (r:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hr
  have h1 := mul_le_mul_of_nonneg_left hB' (scale_pos f p k).le
  have h2 := mul_le_mul hd hR (Nat.cast_nonneg r) (scale_pos f p k).le
  nlinarith [h1,h2]
end Erdos1991Cesaro.FixedCheb
