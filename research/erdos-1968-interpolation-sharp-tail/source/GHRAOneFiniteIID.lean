module
public import GHRAOneBase
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Finset
open scoped BigOperators Classical Topology ENNReal

variable {K : Set ℂ}

/-- Primitive finite product law: no dependence on countable-product
or iid process infrastructure. -/
def finiteIID (μ : Measure K) (n : ℕ) : Measure (Fin n→K) :=
  Measure.pi (fun _ : Fin n=>μ)

instance finIID_probability (μ : Measure K) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (finiteIID μ n) := by unfold finiteIID; infer_instance

theorem finite_eval (μ : Measure K) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun z : Fin n→K=>z i) (finiteIID μ n) μ :=
  measurePreserving_eval (fun _ : Fin n=>μ) i

theorem finite_pair_eval (μ : Measure K) [IsProbabilityMeasure μ] {n : ℕ}
    (i j : Fin n) (hij:i≠j) :
    MeasurePreserving (fun z : Fin n→K=>(z i,z j)) (finiteIID μ n) (μ.prod μ) := by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  obtain ⟨k,hk⟩:=Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>K) i
  have he : MeasurePreserving e (finiteIID μ (m+1)) (μ.prod (finiteIID μ m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m+1)=>μ) i
  have hmap : MeasurePreserving (fun z : K×(Fin m→K)=>(z.1,z.2 k))
      (μ.prod (finiteIID μ m)) (μ.prod μ) := by
    refine ⟨measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd),?_⟩
    have h:=Measure.map_prod_map (f:=id) (g:=fun z : Fin m→K=>z k)
      μ (finiteIID μ m) measurable_id (measurable_pi_apply k)
    rw [Measure.map_id,(finite_eval μ k).map_eq] at h
    exact h.symm
  rw [←hk]
  exact hmap.comp he

/-- Integration under a finite coordinate projection. -/
theorem finite_eval_integral (μ : Measure K) [IsProbabilityMeasure μ] {n : ℕ}
    (i : Fin n) (f : K→ℝ) (hf:Measurable f) :
    (∫ z, f (z i) ∂finiteIID μ n) = ∫ x,f x ∂μ := by
  calc
    (∫ z, f (z i) ∂finiteIID μ n) =
      ∫ x,f x ∂Measure.map (fun z : Fin n→K=>z i) (finiteIID μ n) :=
        (integral_map (μ:=finiteIID μ n) (measurable_pi_apply i).aemeasurable
          hf.stronglyMeasurable.aestronglyMeasurable).symm
    _ = ∫ x,f x ∂μ := by rw [(finite_eval μ i).map_eq]

theorem finite_pair_integral (μ : Measure K) [IsProbabilityMeasure μ] {n : ℕ}
    (i j : Fin n) (hij:i≠j) (g : K×K→ℝ) (hg:Measurable g) :
    (∫ z, g (z i,z j) ∂finiteIID μ n) = ∫ xy,g xy ∂(μ.prod μ) := by
  have he := finite_pair_eval μ i j hij
  rw [←he.map_eq,integral_map he.measurable.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable]

def finiteAverage (n:ℕ) (f:K→ℝ) (z : Fin n→K) : ℝ :=
  (∑ i:Fin n,f (z i))/(n:ℝ)

theorem finiteAverage_measurable (n:ℕ) (f:K→ℝ) (hf:Measurable f) :
    Measurable (finiteAverage n f) := by
  unfold finiteAverage
  apply Measurable.div_const
  exact Finset.measurable_sum Finset.univ (fun i _ => hf.comp (measurable_pi_apply i))

theorem finiteAverage_integrable (μ : Measure K) [IsProbabilityMeasure μ]
    (n:ℕ) (f:K→ℝ) (hf:Integrable f μ) :
    Integrable (finiteAverage n f) (finiteIID μ n) := by
  unfold finiteAverage
  exact (integrable_finsetSum Finset.univ (fun i _ =>
    (finite_eval μ i).integrable_comp_of_integrable hf)).div_const _

theorem integral_finiteAverage (μ : Measure K) [IsProbabilityMeasure μ]
    {n:ℕ} (hn:0<n) (f:K→ℝ) (hf:Measurable f) (hi:Integrable f μ) :
    (∫ z,finiteAverage n f z ∂finiteIID μ n)=∫ x,f x ∂μ := by
  unfold finiteAverage
  rw [integral_div,integral_finsetSum (f:=fun (i:Fin n) (z:Fin n→K)=>f (z i))
    Finset.univ (fun i _ => (finite_eval μ i).integrable_comp_of_integrable hi)]
  simp_rw [finite_eval_integral μ _ f hf]
  simp [nsmul_eq_mul, (show (n:ℝ)≠0 by positivity)]

theorem finiteAverage_sub (n:ℕ) (f g:K→ℝ) (z:Fin n→K) :
    finiteAverage n (fun x=>f x-g x) z=finiteAverage n f z-finiteAverage n g z := by
  unfold finiteAverage
  rw [Finset.sum_sub_distrib,sub_div]

theorem finiteAverage_abs_le (n:ℕ) (f:K→ℝ) (z:Fin n→K) :
    |finiteAverage n f z|≤finiteAverage n (fun x=>|f x|) z := by
  unfold finiteAverage
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)

theorem finiteAverage_const {n:ℕ} (hn:0<n) (c:ℝ) (z:Fin n→K) :
    finiteAverage n (fun _=>c) z=c := by
  unfold finiteAverage
  simp [nsmul_eq_mul,(show (n:ℝ)≠0 by positivity)]

/-- Exact second moment of a finite average of a centered real L² variable.
The off-diagonal pair terms factor as zero; no probability-moment imports. -/
theorem finiteAverage_center_sq (μ : Measure K) [IsProbabilityMeasure μ]
    {n:ℕ} (hn:0<n) (g:K→ℝ) (hg:Measurable g)
    (hg1:Integrable g μ) (hg2:Integrable (fun x=>g x^2) μ)
    (hmean:(∫x,g x ∂μ)=0) :
    Integrable (fun z=>finiteAverage n g z^2) (finiteIID μ n) ∧
    (∫ z,finiteAverage n g z^2 ∂finiteIID μ n) =
       (∫ x,g x^2 ∂μ)/(n:ℝ) := by
  let P:=finiteIID μ n
  have hInt (i j:Fin n) : Integrable (fun z:Fin n→K=>g (z i)*g (z j)) P := by
    by_cases hij:i=j
    · subst j
      change Integrable (fun z:Fin n→K=>g (z i)*g (z i)) (finiteIID μ n)
      simpa only [pow_two,Function.comp_def] using
        (finite_eval μ i).integrable_comp_of_integrable hg2
    · exact (finite_pair_eval μ i j hij).integrable_comp_of_integrable (hg1.mul_prod hg1)
  have hPair (i j:Fin n) : (∫ z,g (z i)*g (z j) ∂P) =
      if i=j then ∫ x,g x^2 ∂μ else 0 := by
    by_cases hij:i=j
    · subst j
      change (∫ z,g (z i)*g (z i) ∂finiteIID μ n)=
        if i=i then ∫ x,g x^2 ∂μ else 0
      rw [show (if i=i then (∫ x,g x^2 ∂μ) else 0) = (∫ x,g x^2 ∂μ) by simp]
      simp_rw [←pow_two]
      exact finite_eval_integral μ i (fun x=>g x^2) (hg.pow_const 2)
    · rw [if_neg hij]
      change (∫ z,(fun xy:K×K=>g xy.1*g xy.2) (z i,z j) ∂finiteIID μ n)=0
      calc
        (∫ z,(fun xy:K×K=>g xy.1*g xy.2) (z i,z j) ∂finiteIID μ n) =
            ∫ xy,g xy.1*g xy.2 ∂(μ.prod μ) :=
          finite_pair_integral μ i j hij (fun xy:K×K=>g xy.1*g xy.2)
            ((hg.comp measurable_fst).mul (hg.comp measurable_snd))
        _ = 0 := by rw [integral_prod_mul,hmean,zero_mul]
  have heq (z:Fin n→K) : finiteAverage n g z^2 =
      ((∑ i:Fin n,∑ j:Fin n,g (z i)*g (z j)))/(n:ℝ)^2 := by
    unfold finiteAverage
    rw [div_pow,pow_two,Finset.sum_mul_sum] <;> ring
  have hIntAll : Integrable (fun z:Fin n→K=>finiteAverage n g z^2) P := by
    simp_rw [heq]
    exact (integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _=>hInt i j))).div_const _
  refine ⟨hIntAll,?_⟩
  simp_rw [heq]
  rw [integral_div,integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _=>hInt i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _=>hInt _ j),hPair]
  simp [nsmul_eq_mul]
  field_simp [show (n:ℝ)≠0 by positivity] <;> ring

end GHRAOne
