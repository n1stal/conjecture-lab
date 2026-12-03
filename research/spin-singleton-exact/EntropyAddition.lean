import EntropyAdditionStep
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma negMulLog_increment_bound (b s t : ℝ) (hb : 0<b) (hs : 0≤s) (hst : s≤t) :
    Real.negMulLog (b+t)-Real.negMulLog (b+s)≤
      (t-s)*(-1-Real.log (b+t))+(t-s)^2/b := by
  have hbs : 0<b+s := by linarith
  have hbt : 0<b+t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hbs hbt)
  rw [Real.log_div hbs.ne' hbt.ne'] at hlog
  calc
    _ = -(t-s)*Real.log (b+t)+(b+s)*(Real.log (b+s)-Real.log (b+t)) := by
      simp [Real.negMulLog]
      ring
    _ ≤ -(t-s)*Real.log (b+t)+(b+s)*((b+s)/(b+t)-1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlog hbs.le) _
    _ = (t-s)*(-1-Real.log (b+t))+(t-s)^2/(b+t) := by
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (sq_nonneg _) hb (by linarith : b≤b+t)

/-- Generic archimedean telescoping argument: right-log finite increments imply
exact scalar entropy increment, without differentiability of the target function. -/
theorem sharp_from_steps (E : ℝ→ℝ) (b : ℝ) (hb : 0<b)
    (hstep : ∀ s t:ℝ,0≤s→s≤t→(t-s)*(-1-Real.log (b+t))≤ E t-E s)
    (u : ℝ) (hu : 0≤u) :
    Real.negMulLog (b+u)-Real.negMulLog b ≤ E u-E 0 := by
  let G (t : ℝ) := E t-Real.negMulLog (b+t)
  have hG (s t : ℝ) (hs : 0≤s) (ht : s≤t) :
      G s-(t-s)^2/b≤G t := by
    unfold G
    linarith [hstep s t hs ht,negMulLog_increment_bound b s t hb hs ht]
  have hpart (N : ℕ) (hN : 0<N) : G 0-u^2/((N:ℝ)*b)≤G u := by
    have hNr : 0<(N:ℝ) := by exact_mod_cast hN
    let d : ℝ := u/(N:ℝ)
    have hd : 0≤d := div_nonneg hu hNr.le
    have hi (j : ℕ) : G 0-(j:ℝ)*d^2/b≤G ((j:ℝ)*d) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj : 0<=(j:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) hd
        have hj' : (j:ℝ)*d≤((j+1:ℕ):ℝ)*d := by
          simp only [Nat.cast_add,Nat.cast_one]
          nlinarith
        -- multiplication is an argument to hG, not an inequality product
        have hs' := hG ((j:ℝ)*d) (((j+1:ℕ):ℝ)*d) hj hj'
        have hdiff : ((j+1:ℕ):ℝ)*d-(j:ℝ)*d=d := by simp;ring
        rw [hdiff] at hs'
        rw [Nat.cast_succ]
        simp only [Nat.cast_succ] at hs'
        have herr : ((j:ℝ)+1)*d^2/b=(j:ℝ)*d^2/b+d^2/b := by ring
        rw [herr]
        linarith [ih,hs']
    have hNdu : (N:ℝ)*d=u := by
      unfold d
      field_simp
    have hErr : (N:ℝ)*d^2/b=u^2/((N:ℝ)*b) := by
      unfold d
      field_simp
    have h := hi N
    rwa [hNdu,hErr] at h
  by_contra h
  push Not at h
  have hgap : 0<G 0-G u := by unfold G; simp; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (u^2/(b*(G 0-G u)))
  have hNpos : 0<N := by
    have hnon : 0≤u^2/(b*(G 0-G u)) := by positivity
    have hpos : 0<(N:ℝ) := lt_of_le_of_lt hnon hN
    exact_mod_cast hpos
  have hNr : 0<(N:ℝ) := by exact_mod_cast hNpos
  have hmul := (div_lt_iff₀ (mul_pos hb hgap)).1 hN
  have herr : u^2/((N:ℝ)*b)<G 0-G u := by
    apply (div_lt_iff₀ (mul_pos hNr hb)).2
    nlinarith
  linarith [hpart N hNpos]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Actual finite complex PSD matrix entropy obeys the sharp aligned increment
bound, with no requirement that the added density be pure or commute. -/
theorem entropy_add_expectation {A B : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hB1 : rt B=1) (c : ℝ) (hc : 0≤c) (hmean : rt (B*A)≤c)
    (u : ℝ) (hu : 0≤u) :
    Real.negMulLog (c+u)-Real.negMulLog c ≤ addEntropy ha hb u-addEntropy ha hb 0 := by
  have hpos (b : ℝ) (h : 0<b) (hm : rt (B*A)≤b) :
      Real.negMulLog (b+u)-Real.negMulLog b ≤ addEntropy ha hb u-addEntropy ha hb 0 :=
    sharp_from_steps (addEntropy ha hb) b h (fun s t hs ht=>addEntropy_step ha hb hB1 b h hm s t hs ht) u hu
  let g (r : ℝ) := addEntropy ha hb u-addEntropy ha hb 0
    - (Real.negMulLog (c+r+u)-Real.negMulLog (c+r))
  have hcont : Continuous g :=
    continuous_const.sub ((Real.continuous_negMulLog.comp
      ((continuous_const.add continuous_id).add continuous_const)).sub
      (Real.continuous_negMulLog.comp (continuous_const.add continuous_id)))
  have hclosed : IsClosed {r | 0≤g r} := isClosed_le continuous_const hcont
  have hsub : Set.Ioi (0:ℝ) ⊆ {r|0≤g r} := by
    intro r hr
    have hr' : 0<r := hr
    exact sub_nonneg.mpr (hpos (c+r) (add_pos_of_nonneg_of_pos hc hr') (by linarith [hmean,hr']))
  have hz : (0:ℝ)∈closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi];simp
  have h := closure_minimal hsub hclosed hz
  change 0≤g 0 at h
  simp only [g,add_zero] at h
  linarith

#print axioms entropy_add_expectation
end
end SpinEntropy
