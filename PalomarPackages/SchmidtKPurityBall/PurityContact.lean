module
public import SparseDensity
public import Mathlib.Tactic.FunProp

@[expose] public section
open Matrix Filter
open scoped Topology BigOperators ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Physical purity, the real part of the ordinary matrix trace of ρ². -/
def purity {K : Type*} [Fintype K] (X : Matrix K K ℂ) := (X*X).trace.re

def hole (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) : Matrix (I×J) (I×J) ℂ :=
  diagonal (fun i => if i=key a b 0 0 then 0 else 1)

theorem raw_zero (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) : raw a b 0 = hole a b := by
  ext i j
  by_cases h : i=j
  · subst j; by_cases hi : i=key a b 0 0 <;> simp [raw,hole,diagR,sym,Matrix.single_apply,hi]
  · simp [raw,hole,diagR,sym,Matrix.single_apply,Matrix.diagonal_apply,h]

theorem hole_sq (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) : hole a b * hole a b = hole a b := by
  rw [hole,diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem purity_zero (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) :
    purity (density a b 0) = ((Fintype.card (I×J):ℝ)-1)⁻¹ := by
  have he : density a b 0 * density a b 0 = (total I J 0)⁻¹ • density a b 0 := by
    simp only [density,raw_zero,smul_mul_assoc,mul_smul_comm,hole_sq]
  rw [purity,he,trace_smul,density_trace]
  rw [Complex.smul_re]; change (total I J 0)⁻¹ * 1 = _
  simp [total]

theorem raw_entry_continuous (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (p q : I×J) :
    Continuous (fun t => raw a b t p q) := by
  simp only [raw,Matrix.add_apply,Matrix.diagonal_apply,diagR,sym,Matrix.single_apply]
  split_ifs <;> fun_prop

theorem density_entry_continuous (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (p q : I×J) :
    Continuous (fun t => density a b t p q) := by
  have hc : Continuous (total I J) := by unfold total; fun_prop
  exact (hc.inv₀ (fun t => (total_pos a b t).ne')).smul (raw_entry_continuous a b p q)

theorem purity_density_continuous (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) :
    Continuous (fun t => purity (density a b t)) := by
  apply Complex.continuous_re.comp
  unfold Matrix.trace Matrix.diag
  apply continuous_finsetSum
  intro i _
  simp only [Matrix.mul_apply]
  apply continuous_finsetSum
  exact fun k _ => (density_entry_continuous a b i k).mul (density_entry_continuous a b k i)

/-- All local dimensions admitting a 3×3 subsystem: a family of actual trace-one
PPT entangled states with purities tending to the Gurvits–Barnum threshold as
t tends to zero from above. The endpoint is separable, not entangled. -/
theorem PPT_entangled_purities_tend_to_GurvitsBarnum {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ ρ : ℝ → Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      (∀ t, 0 < t → 2*t ≤ 1 → (ρ t).trace = 1 ∧ (ρ t).PosSemidef ∧
        (HildebrandPhysical.pt (ρ t)).PosSemidef ∧ ¬ Separable (ρ t)) ∧
      Tendsto (fun t => purity (ρ t)) (𝓝[>] (0:ℝ))
        (𝓝 (((m*n:ℕ):ℝ)-1)⁻¹) := by
  let a := Fin.castLEEmb hm
  let b := Fin.castLEEmb hn
  refine ⟨density a b, fun _ ht hn' => density_PPT_entangled a b ht hn',?_⟩
  have h := (purity_density_continuous a b).continuousAt (x:=0)
  have h' := h.tendsto.mono_left (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0)
  simpa only [purity_zero,Fintype.card_prod,Fintype.card_fin] using h'

#print axioms PPT_entangled_purities_tend_to_GurvitsBarnum
end
end PPTBoundary
