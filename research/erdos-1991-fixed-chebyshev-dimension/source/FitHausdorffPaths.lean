module
public import FitHausdorffTransfer
public import FitHausdorffCos
public import FixedChebKernelBase

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set
open scoped ENNReal NNReal BigOperators

/-- Left and right endpoints for a genuine path of binary integer indices. -/
def pathLeft (v : ℕ → ℕ) (d : ℕ) : ℝ := (v d : ℝ)*dyWidth d
def pathRight (v : ℕ → ℕ) (d : ℕ) : ℝ := ((v d : ℝ)+1)*dyWidth d
def normalizedPoint (v : ℕ → ℕ) : ℝ := sSup (Set.range (pathLeft v))

theorem normalizedPoint_mem (v : ℕ → ℕ)
    (hv : ∀ d, 2*v d ≤ v (d+1) ∧ v (d+1) ≤ 2*v d+1) (d : ℕ) :
    normalizedPoint v ∈ Icc (pathLeft v d) (pathRight v d) := by
  have hw (k:ℕ) : 0 ≤ dyWidth k := by dsimp [dyWidth]; positivity
  have hlo : Monotone (pathLeft v) := by
    apply monotone_nat_of_le_succ
    intro k
    have H : 2*(v k:ℝ) ≤ (v (k+1):ℝ) := by exact_mod_cast (hv k).1
    have HH := mul_le_mul_of_nonneg_right H (hw k)
    simpa [pathLeft,dyWidth,pow_succ] using (show
        (v k:ℝ) * dyWidth k ≤ (v (k+1):ℝ) * (dyWidth k * (1/2)) by linarith)
  have hhi : Antitone (pathRight v) := by
    apply antitone_nat_of_succ_le
    intro k
    have H : (v (k+1):ℝ) ≤ 2*(v k:ℝ)+1 := by exact_mod_cast (hv k).2
    have HH := mul_le_mul_of_nonneg_right H (hw k)
    simpa [pathRight,dyWidth,pow_succ] using (show
      ((v (k+1):ℝ)+1) * (dyWidth k*(1/2)) ≤ ((v k:ℝ)+1)*dyWidth k by linarith)
  have hself (n:ℕ) : pathLeft v n ≤ pathRight v n :=
    mul_le_mul_of_nonneg_right (by linarith) (hw n)
  have hb (m n:ℕ) : pathLeft v m ≤ pathRight v n := by
    rcases le_total m n with h|h
    · exact (hlo h).trans (hself n)
    · exact (hself m).trans (hhi h)
  have hbound : BddAbove (range (pathLeft v)) :=
    ⟨pathRight v 0, by rintro x ⟨m,rfl⟩; exact hb m 0⟩
  exact ⟨le_csSup hbound (mem_range_self d),
    csSup_le (range_nonempty _) (by rintro x ⟨m,rfl⟩; exact hb m d)⟩

/-- Even when the shared point is a common endpoint there are at most
five *closed* depth-d cells that can meet the triple window. -/
theorem five_neighbors {x : ℝ} {d v : ℕ} {z : ℤ}
    (hc : x ∈ Icc ((v:ℝ)*dyWidth d) (((v:ℝ)+1)*dyWidth d))
    (ht : x ∈ thickDyadic d z) :
    ∃ r : Fin 5, v = (z - 2 + (r.val : ℤ)).toNat := by
  have hpos : 0<dyWidth d := by dsimp [dyWidth]; positivity
  have hlo : (z:ℝ)-1 ≤ (v:ℝ)+1 := (mul_le_mul_iff_left₀ hpos).1 (ht.1.trans hc.2)
  have hhi : (v:ℝ) ≤ (z:ℝ)+2 := (mul_le_mul_iff_left₀ hpos).1 (hc.1.trans ht.2)
  have hzlo : z-2 ≤ (v:ℤ) := by exact_mod_cast (show (z:ℝ)-2 ≤ (v:ℝ) by linarith)
  have hzhi : (v:ℤ) ≤ z+2 := by exact_mod_cast hhi
  let r : ℕ := ((v:ℤ)-(z-2)).toNat
  have rr : (r:ℤ) = (v:ℤ)-(z-2) := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨r,by omega⟩, ?_⟩
  change v = (z-2+(r:ℤ)).toNat
  have h : z-2+(r:ℤ) = (v:ℤ) := by omega
  simp [h]

/-- Metric transfer for a countable symbolic cutset estimate, stated
directly with the (possibly repeating) index family needed by this
argument. For duplicates an indexed weighted sum dominates its set sum. -/
theorem angular_dim_of_indexed_cylinderFloor
    {β : Type*} (P : Set β) (idx : β → ℕ → ℕ) (a b : ℝ) (hab : a<b)
    (s : ℝ≥0) (hs : 0<s) (hs1 : s≤1)
    (hstep : ∀ p∈P,∀ d, 2*idx p d ≤ idx p (d+1) ∧ idx p (d+1) ≤ 2*idx p d+1)
    (hcover : ∀ D W : ℕ × Fin 5 → ℕ,
      (∀ p∈P, ∃ i, idx p (D i)=W i) →
        1 ≤ ∑' i, dyWeight s (D i)) :
    (s:ℝ≥0∞) ≤ dimH ((fun p => a+(b-a)*normalizedPoint (idx p)) '' P) := by
  classical
  let S := (fun p => normalizedPoint (idx p)) '' P
  have hfloor : ThickContentFloor S s (1/5) := by
    intro d z hS
    let D : ℕ × Fin 5 → ℕ := fun i => d i.1
    let W : ℕ × Fin 5 → ℕ := fun i => (z i.1-2+((i.2.val):ℤ)).toNat
    have hcov : ∀ p∈P, ∃ i, idx p (D i)=W i := by
      intro p hp
      obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (hS (Set.mem_image_of_mem _ hp))
      obtain ⟨r,hr⟩ := five_neighbors (normalizedPoint_mem (idx p) (hstep p hp) (d i)) hi
      exact ⟨(i,r),hr⟩
    have h := hcover D W hcov
    have hsums : (∑' i : ℕ × Fin 5, dyWeight s (D i)) =
        5 * ∑' i,dyWeight s (d i) := by
      rw [ENNReal.tsum_prod']
      simp [D,tsum_fintype, Finset.sum_const, nsmul_eq_mul, ENNReal.tsum_mul_left]
    rw [hsums] at h
    change ((1/5 : ℝ≥0):ℝ≥0∞) ≤ _
    rw [ENNReal.coe_div (by norm_num : (5:ℝ≥0) ≠ 0), ENNReal.coe_one]
    norm_num only [ENNReal.coe_ofNat]
    have hh := mul_le_mul_right h (5:ℝ≥0∞)⁻¹
    simpa [← mul_assoc, div_eq_mul_inv, ENNReal.inv_mul_cancel (by norm_num : (5:ℝ≥0∞) ≠ 0) (by norm_num : (5:ℝ≥0∞) ≠ ⊤)] using hh
  have hdim := dimH_of_thickContentFloor hs hs1 (by norm_num : (0:ℝ≥0)<1/5) hfloor
  calc
    (s:ℝ≥0∞) ≤ dimH S := hdim
    _ = dimH ((fun x : ℝ => a+(b-a)*x) '' S) :=
      (dimH_affine_image_eq S a (b-a) (sub_ne_zero.mpr hab.ne')).symm
    _ = _ := by congr 1; simp [S, Set.image_image, Function.comp_def]

/-- A point on a symbolic path lies in the actual affine closed cylinder,
including dyadic endpoints and the constant-one path. -/
theorem affinePoint_mem_cell (v : ℕ → ℕ)
    (hv : ∀ d, 2*v d ≤ v (d+1) ∧ v (d+1) ≤ 2*v d+1)
    {a b : ℝ} (hab : a<b) (d : ℕ) :
    a+(b-a)*normalizedPoint v ∈ cell a b d (v d) := by
  obtain ⟨hlo,hhi⟩ := normalizedPoint_mem v hv d
  have hpow : dyWidth d = ((2:ℝ)^d)⁻¹ := by simp [dyWidth,one_div,inv_pow]
  dsimp [pathLeft,pathRight] at hlo hhi
  rw [hpow] at hlo hhi
  dsimp [cell]
  constructor
  · simpa only [div_eq_mul_inv,mul_assoc] using
      add_le_add_right (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hab.le)) a
  · simpa only [div_eq_mul_inv,mul_assoc] using
      add_le_add_right (mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hab.le)) a

end Erdos1991Cesaro.FixedCheb
