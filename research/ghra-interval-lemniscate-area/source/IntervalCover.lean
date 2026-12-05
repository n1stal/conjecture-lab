module
public import IntervalExclusion
public import IntervalArea

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace GhRaInterval2026
open Polynomial Finset MeasureTheory Metric
open scoped BigOperators Classical ENNReal

theorem subsequence_parameters {m:ℕ} (hm:0<m) :
    m^5≤m^7 ∧
    (∀i∈movedIndices (m^7) (m^5),offset i≤Real.pi^2/(m:ℝ)^4) ∧
    (m:ℝ)/3≤∑ i∈movedIndices (m^7) (m^5),offset i := by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hnk:m^7=m^5*m^2:=by ring
  have hk:m^5≤m^7:=by
    rw [hnk]
    exact Nat.le_mul_of_pos_right _ (pow_pos hm 2)
  refine ⟨hk,?_,?_⟩
  · intro i hi
    have hiN:i.val<m^5:=by simpa [movedIndices] using hi
    have hiK:((i.val+1:ℕ):ℝ)≤(m:ℝ)^5:=by
      exact_mod_cast (Nat.succ_le_of_lt hiN)
    have hsq:=pow_le_pow_left₀ (show 0≤((i.val+1:ℕ):ℝ) by positivity) hiK 2
    calc
      offset i ≤ Real.pi^2*((i.val+1:ℕ):ℝ)^2/((m:ℝ)^7)^2:=by
        simpa using offset_upper i
      _ ≤ Real.pi^2*((m:ℝ)^5)^2/((m:ℝ)^7)^2:=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (by positivity)
      _ = _:=by field_simp [hmR.ne'] <;> ring
  · have hs:=moved_sum_lower hk
    have hid:((m^5:ℕ):ℝ)^3/(3*((m^7:ℕ):ℝ)^2)=(m:ℝ)/3:=by
      push_cast
      field_simp [hmR.ne'] <;> ring
    rwa [hid] at hs

/-- Literal containment, in the actual complex plane, of the entire unit
lemniscate of the explicit degree m^7 polynomial. -/
theorem endpoint_sequence_cover {m:ℕ} (hm:61≤m) :
    unitSet (endpointPolynomial (m^7) (m^5)) ⊆
      Metric.ball (-2:ℂ) (16*Real.pi^2/(m:ℝ)^4) ∪
      {z:ℂ | |z.re|<3 ∧ |z.im|<120/(m:ℝ)^8} := by
  have hm0:0<m:=by omega
  have hmR:0<(m:ℝ):=by exact_mod_cast hm0
  have hm61:(61:ℝ)≤m:=by exact_mod_cast hm
  have hn:0<m^7:=pow_pos hm0 7
  obtain ⟨hk,hupper,hsum⟩:=subsequence_parameters hm0
  intro z hz
  by_cases hpatch:z∈Metric.ball (-2:ℂ) (16*Real.pi^2/(m:ℝ)^4)
  · exact Or.inl hpatch
  have hsize:16*Real.pi^2/(m:ℝ)^4≤‖z+2‖:=by
    apply le_of_not_gt
    intro h
    apply hpatch
    simpa [Metric.mem_ball,dist_eq_norm,sub_neg_eq_add] using h
  have hr:0<‖z+2‖:=(by positivity : 0<16*Real.pi^2/(m:ℝ)^4).trans_le hsize
  have hd:∀i∈movedIndices (m^7) (m^5),offset i≤‖z+2‖/16:=by
    intro i hi
    have h:=hupper i hi
    have hsize':16*(Real.pi^2/(m:ℝ)^4)≤‖z+2‖:=by
      simpa [mul_div_assoc] using hsize
    linarith
  have hd0:∀i∈movedIndices (m^7) (m^5),0≤offset i:=
    fun i _=>(offset_pos i).le
  have haway:∀i∈movedIndices (m^7) (m^5),0<‖z+2-(offset i:ℂ)‖:=
    fun i hi=>real_displacement_pos hr (hd0 i hi) (hd i hi)
  have hid:=endpoint_away_identity hn haway
  change ‖(endpointPolynomial (m^7) (m^5)).eval z‖<1 at hz
  have hz3:‖z‖<3:=endpoint_norm_outside (n:=m^7) (k:=m^5) hz
  have hr5:‖z+2‖<5:=by
    have h:=norm_add_le z (2:ℂ)
    norm_num at h
    linarith
  by_cases hcone:‖z+2‖/2≤(z+2).re
  · have hc:=correction_forward hr hd0 hd hcone
    let S:ℝ:=∑ i∈movedIndices (m^7) (m^5),offset i
    have hS:0≤S:=by
      dsimp [S]
      linarith
    have hSL:(m:ℝ)/60≤S/20:=by dsimp [S]; linarith
    have hcomp:S/20≤S/(4*‖z+2‖):=
      div_le_div_of_nonneg_left hS (by positivity) (by linarith)
    have hcl:(m:ℝ)/60≤correction (m^7) (m^5) z:=
      hSL.trans (hcomp.trans hc)
    have hq:‖(intervalQ (m^7)).eval z‖<60/(m:ℝ):=by
      apply lt_of_not_ge
      intro hq'
      have ht: (60/(m:ℝ))*((m:ℝ)/60)≤
          ‖(intervalQ (m^7)).eval z‖*correction (m^7) (m^5) z:=
        mul_le_mul hq' hcl (by positivity) (norm_nonneg _)
      have he:(60/(m:ℝ))*((m:ℝ)/60)=1:=by field_simp [hmR.ne']
      rw [he,←hid] at ht
      linarith
    have hε:60/(m:ℝ)≤1:=(div_le_one hmR).2 (by linarith)
    obtain ⟨hre,him⟩:=intervalQ_small_rectangle hn hε hq
    refine Or.inr ⟨hre,?_⟩
    have he:2*(60/(m:ℝ))/((m^7:ℕ):ℝ)=120/(m:ℝ)^8:=by
      push_cast
      field_simp [hmR.ne'] <;> ring
    rwa [he] at him
  · have hsmall:16/(m:ℝ)^4≤‖z+2‖:=by
      have hp:1≤Real.pi^2:=by
        nlinarith [Real.one_le_pi_div_two,Real.pi_pos]
      apply le_trans _ hsize
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hc:=correction_uniform hr hd0 hd
    rw [movedIndices_card hk] at hc
    have hbad:=subsequence_nonforward_excluded hm0 hsmall (lt_of_not_ge hcone) hc hid
    exact (not_lt_of_ge hbad.le hz).elim

theorem endpoint_sequence_area {m:ℕ} (hm:61≤m) :
    unitArea (endpointPolynomial (m^7) (m^5))≤
      (256*Real.pi^5+1440)/(m:ℝ)^8 := by
  have hmR:0<(m:ℝ):=by
    exact_mod_cast (show 0<m by omega)
  calc
    _ ≤ Real.pi*(16*Real.pi^2/(m:ℝ)^4)^2+12*(120/(m:ℝ)^8):=
      interval_cover_area (by positivity) (by positivity) (endpoint_sequence_cover hm)
    _ = _:=by field_simp [hmR.ne'] <;> ring

#print axioms endpoint_sequence_cover
#print axioms endpoint_sequence_area
end GhRaInterval2026
