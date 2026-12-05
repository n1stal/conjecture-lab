module
public import FixedChebMarkGeometry

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set Finset MeasureTheory
open scoped BigOperators Classical

/-- One integer endpoint r is witnessed at one point of the *closed* fine cell. -/
def shellMark (a b : ℝ) (H : ℕ→ℕ→ℕ→ℝ→ℝ) (D j k w : ℕ) : Prop :=
  ∃ x∈cell a b (k+delay D j) w, ∃ r≤2^k, lam j < |shellPref (2^k) r (H k j) x|

theorem half_lam_pos (j : ℕ) : 0<lam j/2 := by unfold lam; positivity

theorem half_lam_le_one (j : ℕ) : lam j/2≤1 := by
  have h := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j/32)
  unfold lam
  have hh : 1/(2:ℝ)^(j/32)≤1 := (div_le_one (by positivity)).mpr h
  linarith

theorem choose_mark_delay (C a b : ℝ) : ∃ D : ℕ, 2*C*(b-a)≤(2:ℝ)^D := by
  obtain ⟨D,h⟩:=pow_unbounded_of_one_lt (2*C*(b-a)) (by norm_num : (1:ℝ)<2)
  exact ⟨D,h.le⟩

theorem mark_osc_scale (a b C : ℝ) (D : ℕ) (hD : 2*C*(b-a)≤(2:ℝ)^D) (k j : ℕ) :
    C*(2:ℝ)^k*Dyadic.step (b-a) (k+delay D j) ≤ lam j/2 := by
  have hh : C*(b-a)/(2:ℝ)^D≤1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc
    C*(2:ℝ)^k*Dyadic.step (b-a) (k+delay D j) =
        (C*(b-a)/(2:ℝ)^D)/(2:ℝ)^(j/32) := by
          unfold Dyadic.step delay
          rw [pow_add,pow_add]
          field_simp <;> ring
    _ ≤ (1/2)/(2:ℝ)^(j/32) := div_le_div_of_nonneg_right hh (by positivity)
    _ = lam j/2 := by unfold lam; ring

/-- Direct fiber bound in the format of the binary cutset recurrence.
d is the ancestor depth and k=d+j. Finiteness of the bad set's measure is
not an extra assumption; the input is a bound by a finite real number. -/
theorem shellMark_fiber_bound {a b C P : ℝ} (hab:a<b) (hC:0≤C) (hP:0≤P)
    (H : ℕ→ℕ→ℕ→ℝ→ℝ) (D : ℕ) (hD : 2*C*(b-a)≤(2:ℝ)^D)
    (d j v : ℕ) (hv:v<2^d)
    (hlip : ∀ r≤2^(d+j), ∀x∈Icc a b, ∀y∈Icc a b,
      |shellPref (2^(d+j)) r (H (d+j) j) x - shellPref (2^(d+j)) r (H (d+j) j) y|
        ≤ C*(2:ℝ)^(d+j)*|x-y|)
    (hrare : volume {x∈cell a b d v | ∃r≤2^(d+j),
      lam j/2 < |shellPref (2^(d+j)) r (H (d+j) j) x|} ≤
      ENNReal.ofReal (P*(b-a)/(2:ℝ)^d*((2:ℝ)^j)⁻¹*((lam j/2)⁻¹)^4)) :
    (((Finset.range (2^(d+(j+delay D j)))).filter (fun w : ℕ =>
      w / 2^(j+delay D j)=v ∧ shellMark a b H D j (d+j) w)).card:ℝ)
       ≤ (16*P*((2:ℝ)^j)⁻¹*((lam j)⁻¹)^4)*(2:ℝ)^(j+delay D j) := by
  classical
  let S := (Finset.range (2^(d+(j+delay D j)))).filter (fun w : ℕ =>
    w / 2^(j+delay D j)=v ∧ shellMark a b H D j (d+j) w)
  let bad := {x∈cell a b d v | ∃r≤2^(d+j), lam j/2 < |shellPref (2^(d+j)) r (H (d+j) j) x|}
  let eps := 16*P*((2:ℝ)^j)⁻¹*((lam j)⁻¹)^4
  apply Dyadic.rare_fiber a (sub_pos.mpr hab) d (j+delay D j) v S bad eps (by dsimp [eps]; positivity)
  · intro w hw x hx
    obtain ⟨_,hwpar,hm⟩:=Finset.mem_filter.mp hw
    obtain ⟨y,hy,r,hr,hhigh⟩:=hm
    have hc:=Dyadic.halfcell_sub_cell a (b-a) (d+(j+delay D j)) w hx
    have hyr : y∈Dyadic.cell a (b-a) (d+(j+delay D j)) w := by
      simpa only [Dyadic.canonical_cell,Nat.add_assoc] using hy
    have hpar:=Dyadic.cell_sub_parent a (sub_pos.mpr hab) d (j+delay D j) w
    have hxb : x∈cell a b d v := by simpa [Dyadic.canonical_cell,hwpar] using hpar hc
    have hyb : y∈cell a b d v := by simpa [Dyadic.canonical_cell,hwpar] using hpar hyr
    have hxy:=Dyadic.cell_osc a (sub_pos.mpr hab) _ _ hyr hc
    have hdiff:=(hlip r hr y (Dyadic.canonical_sub_Icc hab hv hyb) x (Dyadic.canonical_sub_Icc hab hv hxb)).trans
      (mul_le_mul_of_nonneg_left hxy (by positivity))
    have hscale:=mark_osc_scale a b C D hD (d+j) j
    rw [Nat.add_assoc] at hscale
    have htri := abs_sub_abs_le_abs_sub
      (shellPref (2^(d+j)) r (H (d+j) j) y) (shellPref (2^(d+j)) r (H (d+j) j) x)
    refine ⟨hxb,r,hr,?_⟩
    linarith
  · convert hrare using 2
    dsimp [eps,Dyadic.step]
    rw [div_eq_mul_inv (lam j) 2,mul_inv_rev]
    norm_num <;> ring

end Erdos1991Cesaro.FixedCheb
