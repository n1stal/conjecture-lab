module
public import NormingPackets
public import NormingPolynomial
public import NormingTrace

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Finset Polynomial Matrix
open scoped BigOperators Matrix

/-- Signed-frequency band matrices on the actual disjoint ambient slots. -/
def modeAnalysis {N M : ℕ} (g : ModeKind) (k : ℕ) : Ambient N M → ℂ :=
  Sum.elim (fun _ => 0) (coefKernel g M k)

def frequencyMatrix {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) (k : ℕ) :
    Matrix (Ambient N M) (Ambient N M) ℂ :=
  fun y z => modeVec (M:=M) g nodes k y * modeAnalysis (N:=N) (M:=M) g k z

def bandMatrix {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) (D r : ℕ)
    (f : ℕ → ℕ) : Matrix (Ambient N M) (Ambient N M) ℂ :=
  fun y z => weightedSum D r (fun j => frequencyMatrix g nodes (f j) y z)

def lowMatrix {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) (D r : ℕ) :
    Matrix (Ambient N M) (Ambient N M) ℂ :=
  bandMatrix g nodes D r (fun j => D-j)

def highMatrix {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) (D r : ℕ) :
    Matrix (Ambient N M) (Ambient N M) ℂ :=
  bandMatrix g nodes D r (fun j => D+j)

theorem weightedSum_congr_band {D r : ℕ} {f h : ℕ → ℂ}
    (he : ∀ s < bandCount D r, ∀ a < scale r s, ∀ b < scale r s,
      f (offset (scale r s) a b) = h (offset (scale r s) a b)) :
    weightedSum D r f = weightedSum D r h := by
  unfold weightedSum
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [he s (Finset.mem_range.mp hs) a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)]

theorem weightedSum_zero (D r : ℕ) : weightedSum D r (fun _ => 0) = 0 := by
  simp [weightedSum]

private theorem weightedSum_finset {α : Type*} (D r : ℕ) (S : Finset α)
    (f : ℕ → α → ℂ) :
    weightedSum D r (fun j => ∑ a ∈ S, f j a) =
      ∑ a ∈ S, weightedSum D r (fun j=>f j a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weightedSum]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha, weightedSum_add, ih]

private theorem weightedSum_mul_right (D r : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    weightedSum D r (fun j => f j*c) = weightedSum D r f*c := by
  simpa only [mul_comm] using weightedSum_mul D r c f

@[simp] theorem bandMatrix_inl {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (f : ℕ → ℕ) (y : Ambient N M) (i : Fin N) :
    bandMatrix g nodes D r f y (Sum.inl i) = 0 := by
  simp [bandMatrix,frequencyMatrix,modeAnalysis,weightedSum]

@[simp] theorem lowMatrix_inl {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (y : Ambient N M) (i : Fin N) :
    lowMatrix g nodes D r y (Sum.inl i) = 0 := bandMatrix_inl g nodes _ _ _

@[simp] theorem highMatrix_inl {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (y : Ambient N M) (i : Fin N) :
    highMatrix g nodes D r y (Sum.inl i) = 0 := bandMatrix_inl g nodes _ _ _

private theorem frequency_mulVec {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (k : ℕ) (v : Ambient N M → ℂ) (y : Ambient N M) :
    (frequencyMatrix g nodes k).mulVec v y =
      modeVec (M:=M) g nodes k y * coefficient g M k (fun a=>v (Sum.inr a)) := by
  change (∑ z : Ambient N M, (modeVec g nodes k y * modeAnalysis g k z)*v z) = _
  rw [Fintype.sum_sum_type]
  simp only [modeAnalysis,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,
    Finset.sum_const_zero,zero_add,mul_assoc,coefficient,Finset.mul_sum]

theorem bandMatrix_mulVec {N M D r : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (f : ℕ → ℕ) (v : Ambient N M → ℂ) (y : Ambient N M) :
    (bandMatrix g nodes D r f).mulVec v y =
      weightedSum D r (fun j => modeVec (M:=M) g nodes (f j) y *
        coefficient g M (f j) (fun a=>v (Sum.inr a))) := by
  change (∑ z : Ambient N M, weightedSum D r
    (fun j=>frequencyMatrix g nodes (f j) y z)*v z) = _
  simp_rw [← weightedSum_mul_right]
  rw [← weightedSum_finset]
  congr 1
  funext j
  exact frequency_mulVec g nodes (f j) v y

private theorem frequency_trace {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) (k : ℕ) :
    (frequencyMatrix (M:=M) g nodes k).trace =
      coefficient g M k (fun a=>mode g k (gridAngle M a)) := by
  unfold Matrix.trace frequencyMatrix
  rw [Fintype.sum_sum_type]
  simp only [Matrix.diag,modeAnalysis,Sum.elim_inl,Sum.elim_inr,mul_zero,
    Finset.sum_const_zero,zero_add,coefficient,modeVec,angles]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem lowMatrix_trace {N M D r : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (hM : 0<M) (hDM : 4*D<M) :
    (lowMatrix (M:=M) g nodes D r).trace = (bandCount D r:ℂ) := by
  change (∑ y : Ambient N M, weightedSum D r
    (fun j => frequencyMatrix g nodes (D-j) y y)) = _
  rw [← weightedSum_finset, ← weightedSum_one]
  apply weightedSum_congr_band
  intro s hs a ha b hb
  have h := band_frequency_bounds hs ha hb (D:=D) (r:=r)
  change (frequencyMatrix (M:=M) g nodes (D-offset (scale r s) a b)).trace=1
  rw [frequency_trace,coefficient_mode_orthogonal _ _ _ _ hM (by omega) (by omega)]
  simp

/-- Product-to-sum kernel for all active frequencies, which are positive. -/
private theorem mode_coef_eq (g : ModeKind) (M k : ℕ) (hk : 0<k) (θ : ℝ) (a : Fin M) :
    mode g k θ * coefKernel g M k a =
      (M:ℂ)⁻¹ * (mode g k (θ-gridAngle M a) +
        if g=.interval then mode g k (θ+gridAngle M a) else 0) := by
  cases g with
  | circle =>
    simp only [mode,coefKernel,ite_eq_right (by decide : ModeKind.circle≠ModeKind.interval),add_zero,
      wave_sub_angle]
    ring
  | interval =>
    change mode .interval k θ * ((if k=0 then (1:ℂ) else 2)/(M:ℂ) *
      mode .interval k (gridAngle M a)) = _
    rw [ite_eq_right hk.ne',ite_eq_left rfl,← mode_interval_two_angles]
    ring

private theorem bandMatrix_grid_eq {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (f : ℕ → ℕ)
    (hf : ∀ s < bandCount D r, ∀ a < scale r s, ∀ b < scale r s,
      0<f (offset (scale r s) a b))
    (y : Ambient N M) (a : Fin M) :
    bandMatrix g nodes D r f y (Sum.inr a) =
      (M:ℂ)⁻¹ * (weightedSum D r (fun j=>mode g (f j)
          (angles (M:=M) nodes y-gridAngle M a)) +
        if g=.interval then weightedSum D r (fun j=>mode g (f j)
          (angles (M:=M) nodes y+gridAngle M a)) else 0) := by
  unfold bandMatrix frequencyMatrix
  change weightedSum D r (fun j=>mode g (f j) (angles (M:=M) nodes y) *
    coefKernel g M (f j) a)=_
  cases g with
  | circle =>
    simp only [ite_eq_right (by decide : ModeKind.circle≠ModeKind.interval),add_zero]
    rw [← weightedSum_mul]
    apply weightedSum_congr_band
    intro s hs i hi l hl
    simpa only [ite_eq_right (by decide : ModeKind.circle≠ModeKind.interval),add_zero] using
      mode_coef_eq .circle M _ (hf s hs i hi l hl) (angles (M:=M) nodes y) a
  | interval =>
    simp only [ite_true]
    rw [← weightedSum_add, ← weightedSum_mul]
    apply weightedSum_congr_band
    intro s hs i hi l hl
    simpa only [ite_true] using
      mode_coef_eq .interval M _ (hf s hs i hi l hl) (angles (M:=M) nodes y) a

theorem lowMatrix_grid_eq {N M D r : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (y : Ambient N M) (a : Fin M) :
    lowMatrix g nodes D r y (Sum.inr a) =
      (M:ℂ)⁻¹ * (lowKernel g D r (angles (M:=M) nodes y-gridAngle M a) +
        if g=.interval then lowKernel g D r (angles (M:=M) nodes y+gridAngle M a) else 0) := by
  apply bandMatrix_grid_eq
  intro s hs i hi l hl
  exact (band_frequency_bounds hs hi hl).2.2.1

theorem highMatrix_grid_eq {N M D r : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (y : Ambient N M) (a : Fin M) :
    highMatrix g nodes D r y (Sum.inr a) =
      (M:ℂ)⁻¹ * (highKernel g D r (angles (M:=M) nodes y-gridAngle M a) +
        if g=.interval then highKernel g D r (angles (M:=M) nodes y+gridAngle M a) else 0) := by
  apply bandMatrix_grid_eq
  intro s hs i hi l hl
  have h := (band_frequency_bounds hs hi hl (D:=D)).1
  omega

/-- A shifted grid average for each sign implies the uniform row bound. -/
private theorem rowBound_from_kernel {N M r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (H : Matrix (Ambient N M) (Ambient N M) ℂ)
    (K : ℝ → ℂ) (hM : 0<M)
    (hzero : ∀ y i, H y (Sum.inl i)=0)
    (hgrid : ∀ y a, H y (Sum.inr a)=(M:ℂ)⁻¹ *
      (K (angles (M:=M) nodes y-gridAngle M a) +
        if g=.interval then K (angles (M:=M) nodes y+gridAngle M a) else 0))
    (havg : ∀ θ sgn : ℝ, sgn=1∨sgn= -1 →
      (∑ a : Fin M, ‖K (θ+sgn*gridAngle M a)‖)/(M:ℝ)≤2/((r+1:ℕ):ℝ)) :
    RowBound H (4/((r+1:ℕ):ℝ)) := by
  intro y
  let θ := angles (M:=M) nodes y
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hr : 0<((r+1:ℕ):ℝ) := by positivity
  have hplus := havg θ 1 (Or.inl rfl)
  have hminus := havg θ (-1) (Or.inr rfl)
  simp only [one_mul] at hplus
  simp only [neg_one_mul,← sub_eq_add_neg] at hminus
  rw [Fintype.sum_sum_type]
  simp only [hzero,norm_zero,Finset.sum_const_zero,zero_add]
  calc
    (∑ a : Fin M,‖H y (Sum.inr a)‖) ≤
      ∑ a : Fin M, (M:ℝ)⁻¹*(‖K (θ-gridAngle M a)‖+‖K (θ+gridAngle M a)‖) := by
      apply Finset.sum_le_sum
      intro a _
      rw [hgrid,norm_mul,norm_inv,Complex.norm_natCast]
      change (M:ℝ)⁻¹*‖K (θ-gridAngle M a)+
        (if g=.interval then K (θ+gridAngle M a) else 0)‖≤_
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      cases g with
      | interval => simpa only [ite_true] using norm_add_le (K (θ-gridAngle M a)) (K (θ+gridAngle M a))
      | circle =>
        simp only [ite_eq_right (by decide : ModeKind.circle≠ModeKind.interval),add_zero]
        exact le_add_of_nonneg_right (norm_nonneg _)
    _ = (∑ a : Fin M,‖K (θ-gridAngle M a)‖)/(M:ℝ)+
        (∑ a : Fin M,‖K (θ+gridAngle M a)‖)/(M:ℝ) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      ring
    _ ≤ 4/((r+1:ℕ):ℝ) := by
      have h := add_le_add hminus hplus
      linarith only [h,show 2/((r+1:ℕ):ℝ)+2/((r+1:ℕ):ℝ)=4/((r+1:ℕ):ℝ) by ring]

theorem lowMatrix_rowBound {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (hM : 0<M) (hDM : D≤M) :
    RowBound (lowMatrix (M:=M) g nodes D r) (4/((r+1:ℕ):ℝ)) :=
  rowBound_from_kernel g nodes _ _ hM (lowMatrix_inl g nodes)
    (lowMatrix_grid_eq g nodes) (lowKernel_grid_average g hM hDM)

theorem highMatrix_rowBound {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (hM : 0<M) (hDM : D≤M) :
    RowBound (highMatrix (M:=M) g nodes D r) (4/((r+1:ℕ):ℝ)) :=
  rowBound_from_kernel g nodes _ _ hM (highMatrix_inl g nodes)
    (highMatrix_grid_eq g nodes) (highKernel_grid_average g hM hDM)

/-- The signed band difference has a small bound on every grid-column entry,
rather than on its trace rank. -/
theorem edgeMatrix_entry_bound {N M D r : ℕ} (g : ModeKind)
    (nodes : Fin N → ℝ) (hM : 0<M) (y : Ambient N M) (a : Fin M) :
    ‖(lowMatrix (M:=M) g nodes D r - highMatrix (M:=M) g nodes D r) y (Sum.inr a)‖≤40/(M:ℝ) := by
  let θ := angles (M:=M) nodes y
  change ‖lowMatrix g nodes D r y (Sum.inr a)-highMatrix g nodes D r y (Sum.inr a)‖≤_
  rw [lowMatrix_grid_eq,highMatrix_grid_eq,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast]
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have h : ‖(lowKernel g D r (θ-gridAngle M a) +
      if g=.interval then lowKernel g D r (θ+gridAngle M a) else 0) -
      (highKernel g D r (θ-gridAngle M a) +
      if g=.interval then highKernel g D r (θ+gridAngle M a) else 0)‖≤40 := by
    cases g with
    | circle =>
      simp only [ite_eq_right (by decide : ModeKind.circle≠ModeKind.interval),add_zero]
      exact (edgeKernel_norm_le .circle D r _).trans (by norm_num)
    | interval =>
      simp only [ite_true]
      rw [show (lowKernel .interval D r (θ-gridAngle M a)+lowKernel .interval D r (θ+gridAngle M a))-
        (highKernel .interval D r (θ-gridAngle M a)+highKernel .interval D r (θ+gridAngle M a)) =
        edgeKernel .interval D r (θ-gridAngle M a)+edgeKernel .interval D r (θ+gridAngle M a) by
          unfold edgeKernel; ring]
      exact (norm_add_le _ _).trans (by
        have hh := add_le_add (edgeKernel_norm_le .interval D r (θ-gridAngle M a))
          (edgeKernel_norm_le .interval D r (θ+gridAngle M a))
        norm_num at hh ⊢
        exact hh)
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm.le)).trans_eq (by ring)

end ErdosDiscreteNorm
