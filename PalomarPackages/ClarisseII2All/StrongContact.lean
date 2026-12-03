module
public import PurityContact

@[expose] public section
open Matrix Filter
open scoped Topology BigOperators ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def strongRaw (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) := raw a b t + t^4 • (1 : Matrix (I×J) (I×J) ℂ)

def strongTotal (I J : Type*) [Fintype I] [Fintype J] (t : ℝ) :=
  total I J t + t^4 * (Fintype.card (I×J):ℝ)

def strongDensity (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) := (strongTotal I J t)⁻¹ • strongRaw a b t

theorem strongTotal_pos (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) : 0 < strongTotal I J t :=
  add_pos_of_pos_of_nonneg (total_pos a b t) (by positivity)

theorem strongTrace (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) : (strongDensity a b t).trace = 1 := by
  have he : (strongRaw a b t).trace = (strongTotal I J t:ℂ) := by
    rw [strongRaw,trace_add,trace_smul,trace_raw,Matrix.trace_one]
    simp [strongTotal,Algebra.smul_def]
  rw [strongDensity,trace_smul,he]
  simp [Algebra.smul_def,(strongTotal_pos a b t).ne']

theorem pt_one : HildebrandPhysical.pt (1 : Matrix (I×J) (I×J) ℂ) = 1 := by
  change HildebrandPhysical.pt (diagonal fun _ => 1) = diagonal fun _ => 1
  apply pt_diagonal'

theorem test_one (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) :
    test a b t 1 = 1 + 4*t^2 := by
  simp [test,Matrix.one_apply,key,Prod.ext_iff]; ring

theorem strong_PPT_entangled (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ} (ht : 0<t) (hu : 2*t≤1) :
    (strongDensity a b t).trace=1 ∧ (strongDensity a b t).PosDef ∧
    (HildebrandPhysical.pt (strongDensity a b t)).PosDef ∧ ¬ Separable (strongDensity a b t) := by
  have hc := inv_pos.mpr (strongTotal_pos a b t)
  have hi : (t^4 • (1 : Matrix (I×J) (I×J) ℂ)).PosDef := Matrix.PosDef.one.smul (pow_pos ht 4)
  refine ⟨strongTrace a b t, (Matrix.PosDef.posSemidef_add (raw_psd a b ht.le hu) hi).smul hc,?_,?_⟩
  · change ((strongTotal I J t)⁻¹ • (HildebrandPhysical.pt (raw a b t) +
        t^4 • HildebrandPhysical.pt (1 : Matrix (I×J) (I×J) ℂ))).PosDef
    rw [pt_one]
    exact (Matrix.PosDef.posSemidef_add (raw_pt_psd a b ht.le hu) hi).smul hc
  · intro hs
    have hh := test_nonneg_of_separable a b ht.le hs
    simp only [strongDensity,strongRaw,test_smul,test_add,test_raw,test_one] at hh
    have hp := pow_pos ht 3
    have hx : t * (1+4*t^2) < 2 := by
      have hsq := mul_le_mul_of_nonneg_left hu (show 0≤2*t by positivity)
      have h4 : 4*t^2 ≤ 1 := by nlinarith only [hsq,hu]
      have hs := mul_le_mul_of_nonneg_left h4 ht.le
      nlinarith only [hs,hu]
    have hneg := mul_lt_mul_of_pos_left hx hp
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hc (by nlinarith only [hneg]))

theorem strongEntry_continuous (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (p q : I×J) :
    Continuous (fun t => strongDensity a b t p q) := by
  have hc : Continuous (strongTotal I J) := by unfold strongTotal total; fun_prop
  have hr := raw_entry_continuous a b p q
  change Continuous (fun t : ℝ => (strongTotal I J t)⁻¹ •
    (raw a b t p q + t^4 • (1 : Matrix (I×J) (I×J) ℂ) p q))
  exact (hc.inv₀ (fun t => (strongTotal_pos a b t).ne')).smul (hr.add (by fun_prop))

theorem strong_zero (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) : strongDensity a b 0 = density a b 0 := by
  simp [strongDensity,strongRaw,strongTotal,density]

theorem strongPurity_continuous (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) :
    Continuous (fun t => purity (strongDensity a b t)) := by
  apply Complex.continuous_re.comp
  unfold Matrix.trace Matrix.diag
  apply continuous_finsetSum
  intro i _
  simp only [Matrix.mul_apply]
  apply continuous_finsetSum
  exact fun k _ => (strongEntry_continuous a b i k).mul (strongEntry_continuous a b k i)

/-- Strengthened physical witness: both the density and its actual partial transpose
are strictly positive definite for every small t>0. Neither positive definiteness
nor an ordinary PPT test prevents entanglement arbitrarily near the purity bound. -/
theorem fullrank_PPT_entangled_purities_tend_to_GurvitsBarnum {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ ρ : ℝ → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      (∀ t, 0 < t → 2*t ≤ 1 → (ρ t).trace = 1 ∧ (ρ t).PosDef ∧
        (HildebrandPhysical.pt (ρ t)).PosDef ∧ ¬ Separable (ρ t)) ∧
      Tendsto (fun t => purity (ρ t)) (𝓝[>] (0:ℝ))
        (𝓝 (((m*n:ℕ):ℝ)-1)⁻¹) := by
  let a := Fin.castLEEmb hm
  let b := Fin.castLEEmb hn
  refine ⟨strongDensity a b, fun _ ht hn' => strong_PPT_entangled a b ht hn',?_⟩
  have h := (strongPurity_continuous a b).continuousAt (x:=0)
  have h' := h.tendsto.mono_left (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0)
  simpa only [strong_zero,purity_zero,Fintype.card_prod,Fintype.card_fin] using h'

#print axioms fullrank_PPT_entangled_purities_tend_to_GurvitsBarnum
end
end PPTBoundary
