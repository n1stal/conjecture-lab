module
public import EH1962P5System
public import EH1962P5Pairs
public import EH1962P5Category

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Set Filter Finset MeasureTheory
open scoped BigOperators Classical Topology

/-- A single fixed nonnegative real series; its coefficients do not
depend on the tree whose membership is being tested. -/
def hardDelta : ℕ → ℝ := codeDelta systemCoeff systemBound

def hardSeries : ℕ → ℝ := pairSeries hardDelta

def hardTarget : TreeCode → ℝ := codeTarget systemCoeff systemBound systemRhs

theorem hardDelta_summable_abs : Summable (fun j => |hardDelta j|) :=
  codeDelta_summable_abs systemCoeff systemBound

theorem hardDelta_off (j : ℕ) (hj : ¬ PairLabel j) : hardDelta j=0 :=
  codeDelta_support systemCoeff systemBound systemCoeff_label j hj

theorem hardDelta_abs_le (j : ℕ) : |hardDelta j| ≤ 1 := by
  have hs : |hardDelta j| ≤ ∑' i, |hardDelta i| := by
    simpa using hardDelta_summable_abs.sum_le_tsum ({j} : Finset ℕ)
      (fun i _ => abs_nonneg (hardDelta i))
  have ht : (∑' i, |hardDelta i|) ≤ (1:ℝ)/24 :=
    codeDelta_abs_bound systemCoeff systemBound
  linarith

theorem hardSeries_nonnegative (n : ℕ) : 0 ≤ hardSeries n := by
  unfold hardSeries pairSeries
  dsimp only
  split_ifs with hj h1 h2
  · positivity
  · have hj4 := pairLabel_ge_four hj
    have hr : (4:ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hj4
    have hd := (abs_le.mp (hardDelta_abs_le (Nat.sqrt n))).1
    linarith
  · norm_num
  · norm_num

theorem hardTarget_continuous : Continuous hardTarget :=
  codeTarget_continuous systemCoeff systemBound systemRhs
    systemRhs_bound systemRhs_continuous

theorem hardTarget_abs_le (T : TreeCode) : |hardTarget T| ≤ 1/12 :=
  codeTarget_abs_bound systemCoeff systemBound systemRhs systemRhs_bound T

private theorem signed_hardDelta_abs_le (η : ℕ → Bool) :
    |∑' j, bitSign (η j)*hardDelta j| ≤ 1/24 :=
  codeSigned_delta_abs_bound systemCoeff systemBound η

private theorem finite_even_offset_zero (η : ℕ → Bool) (F : Finset ℕ) (T : TreeCode)
    (h : hardTarget T =
      2*(∑ j ∈ F, (j:ℝ)*bitSign (η j))+
        (∑' j, bitSign (η j)*hardDelta j)) :
    (∑ j ∈ F, (j:ℝ)*bitSign (η j))=0 := by
  let z : ℤ := ∑ j ∈ F, (j:ℤ)*(if η j then 1 else -1)
  have hz : (z:ℝ) = ∑ j ∈ F, (j:ℝ)*bitSign (η j) := by
    simp only [z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro j _
    cases hb : η j <;> simp [bitSign]
  rw [← hz] at h
  have ht := abs_le.mp (hardTarget_abs_le T)
  have hs := abs_le.mp (signed_hardDelta_abs_le η)
  have hlo : (-1:ℝ)<(z:ℝ) := by linarith [ht.1,hs.2]
  have hhi : (z:ℝ)<1 := by linarith [ht.2,hs.1]
  have hzl : (-1:ℤ)<z := by exact_mod_cast hlo
  have hzh : z<1 := by exact_mod_cast hhi
  have hzero : z=0 := by omega
  rw [← hz,hzero]
  norm_num

/-- Exact continuous reduction: a hard target is C₁-attainable if and
only if the given tree code has a genuine infinite branch. -/
theorem hardTarget_mem_iff (T : TreeCode) :
    hardTarget T ∈ attainable hardSeries ↔ T ∈ illFounded := by
  change hardTarget T ∈ attainable (pairSeries hardDelta) ↔ _
  rw [pairSeries_attainable_iff hardDelta hardDelta_summable_abs
    hardDelta_off hardDelta_abs_le]
  constructor
  · rintro ⟨η,F,hF,hw,ht⟩
    have hz := finite_even_offset_zero η F T ht
    have hcode : (∑' j,bitSign (η j)*hardDelta j)=hardTarget T := by
      linarith [ht,hz]
    have he : EqSatisfied T η := (system_equations_iff T η).mp
      ((code_no_carry systemCoeff systemBound systemRhs systemRhs_bound T η).mp hcode)
    exact (system_exists_iff_illFounded T).mp ⟨η,he,hw⟩
  · intro h
    obtain ⟨η,he,hw⟩ := (system_exists_iff_illFounded T).mpr h
    have hcode : (∑' j,bitSign (η j)*hardDelta j)=hardTarget T :=
      (code_no_carry systemCoeff systemBound systemRhs systemRhs_bound T η).mpr
        ((system_equations_iff T η).mpr he)
    refine ⟨η,∅,by simp,hw,?_⟩
    simp [hcode]

theorem hardTarget_preimage : hardTarget ⁻¹' attainable hardSeries = illFounded := by
  ext T
  exact hardTarget_mem_iff T

theorem hardSeries_not_borel : ¬ MeasurableSet (attainable hardSeries) := by
  intro h
  have hm := hardTarget_continuous.measurable h
  rw [hardTarget_preimage] at hm
  exact illFounded_not_measurable hm

/-- Erdős–Hanani (1962), Problem 5, main Borel question: there is an
actual nonnegative real signed series whose full C₁-attainable set
is analytic but not Borel. -/
theorem erdos_hanani_1962_problem5_nonBorel :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧
      AnalyticSet (attainable a) ∧ ¬ MeasurableSet (attainable a) :=
  ⟨hardSeries,hardSeries_nonnegative,attainable_analytic _,hardSeries_not_borel⟩

/-- Sharp analytic complexity, in the standard continuous-reduction
sense for analytic subsets of Baire space. -/
theorem erdos_hanani_1962_problem5_analytic_complete :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ AnalyticSet (attainable a) ∧
      (∀ A : Set BaireCode, AnalyticSet A →
        ∃ f : BaireCode → ℝ, Continuous f ∧ A = f ⁻¹' attainable a) := by
  refine ⟨hardSeries,hardSeries_nonnegative,attainable_analytic _,?_⟩
  intro A hA
  obtain ⟨g,hg,hAg⟩ := analytic_reduces_illFounded hA
  refine ⟨hardTarget ∘ g,hardTarget_continuous.comp hg,?_⟩
  rw [hAg,← hardTarget_preimage]
  rfl

/-- Both explicit yes/no questions of the original Problem 5,
with the general sharp analytic upper class and the specified interval. -/
theorem erdos_hanani_1962_problem5 :
    (∀ a : ℕ → ℝ, AnalyticSet (attainable a)) ∧
    (∃ a : ℕ → ℝ, (∀ n,0 ≤ a n) ∧
      AnalyticSet (attainable a) ∧ ¬ MeasurableSet (attainable a)) ∧
    (∃ a : ℕ → ℝ, (∀ n,0 ≤ a n) ∧
      (∀ x∈Ioo (0:ℝ) 2, ∀ U : Set ℝ, IsOpen U → x∈U →
        ¬ IsMeagre (U∩attainable a)) ∧
      ¬ Ioo (0:ℝ) 2 ⊆ attainable a) :=
  ⟨attainable_analytic,erdos_hanani_1962_problem5_nonBorel,
    erdos_hanani_1962_problem5_category_negative⟩

#print axioms illFounded_not_measurable
#print axioms attainable_analytic
#print axioms erdos_hanani_1962_problem5_nonBorel
#print axioms erdos_hanani_1962_problem5_analytic_complete
#print axioms erdos_hanani_1962_problem5

end ErdosHanani1962
