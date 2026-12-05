module
public import GHRAOneFiniteEmpirical
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Finset
open scoped Topology BigOperators Classical ENNReal

variable {K : Set ℂ}

/-- The actual anchor-deletion coordinate splitting equivalence, not a
surrogate independently resampled array. -/
def coordinateGood (μ : Measure K) (γ : ℝ) (n : ℕ)
    (i : Fin (n+1)) : Set (Fin (n+1)→K) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>K) i ⁻¹' prefixGood μ γ n

theorem coordinateGood_measurable (μ : Measure K) [SFinite μ] (γ : ℝ) (n : ℕ)
    (i : Fin (n+1)) : MeasurableSet (coordinateGood μ γ n i) :=
  (prefixGood_measurable μ γ n).preimage
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>K) i).measurable

theorem coordinateGood_prob (μ : Measure K) [IsProbabilityMeasure μ] (γ : ℝ)
    (n : ℕ) (i : Fin (n+1)) :
    (finiteIID μ (n+1)).real (coordinateGood μ γ n i) =
      (μ.prod (finiteIID μ n)).real (prefixGood μ γ n) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) i
  change MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _=>K) i)
      (finiteIID μ (n+1)) (μ.prod (finiteIID μ n)) at he
  unfold coordinateGood
  rw [measureReal_def,measureReal_def,←he.map_eq,Measure.map_apply he.measurable
    (prefixGood_measurable μ γ n)]

theorem coordinateGood_bounds (μ : Measure K) (γ : ℝ) (n : ℕ)
    (i : Fin (n+1)) (x : Fin (n+1)→K) (h : x∈coordinateGood μ γ n i) :
    (∀ j : Fin (n+1), j≠i → Real.exp (-(γ/16)*((n:ℝ)+1)) < dist (x i) (x j)) ∧
      γ*(n:ℝ)/2≤∑ j∈Finset.univ.erase i,logKernel (x i) (x j) := by
  change x i∈goodAnchors μ γ ∧
    γ*(n:ℝ)/2≤∑ j:Fin n,logKernel (x i) (x (i.succAbove j)) ∧
    (∀ j:Fin n,Real.exp (-(γ/16)*((n:ℝ)+1)) < dist (x i) (x (i.succAbove j))) at h
  constructor
  · intro j hj
    obtain ⟨k,hk⟩:=Fin.exists_succAbove_eq hj
    rw [←hk]
    exact h.2.2 k
  · have h₀:=Fin.sum_univ_succAbove (fun j : Fin (n+1)=>logKernel (x i) (x j)) i
    have h₁:=Finset.sum_erase_add (Finset.univ : Finset (Fin (n+1)))
      (fun j=>logKernel (x i) (x j)) (Finset.mem_univ i)
    have he : (∑ j:Fin n, logKernel (x i) (x (i.succAbove j))) =
       ∑ j∈Finset.univ.erase i,logKernel (x i) (x j) := by linarith
    rw [←he]
    exact h.2.1

/-- Expectation of the literal count of good labels in a single iid tuple.
All n+1 labels have exactly the same probability, via coordinate deletion. -/
theorem exists_many_coordinates (μ : Measure K) [IsProbabilityMeasure μ] (γ c : ℝ) (n : ℕ)
    (hp : c<(μ.prod (finiteIID μ n)).real (prefixGood μ γ n)) :
    ∃ (x : Fin (n+1)→K) (good : Finset (Fin (n+1))),
      c*((n:ℝ)+1)≤(good.card:ℝ) ∧ ∀ i∈good,x∈coordinateGood μ γ n i := by
  classical
  let P := finiteIID μ (n+1)
  let A := fun i : Fin (n+1)=>coordinateGood μ γ n i
  let good := fun x : Fin (n+1)→K=>Finset.univ.filter (fun i=>x∈A i)
  let S : (Fin (n+1)→K)→ℝ := fun x =>
    ∑ i:Fin (n+1),(A i).indicator (1 : (Fin (n+1)→K)→ℝ) x
  have hc (x : Fin (n+1)→K) : S x = ((good x).card:ℝ) := by
    dsimp only [S,good]
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:x∈A i <;> simp [Set.indicator,hi]
  have hI (i : Fin (n+1)) : Integrable ((A i).indicator (1 : (Fin (n+1)→K)→ℝ)) P :=
    (integrable_const (1:ℝ)).indicator (coordinateGood_measurable μ γ n i)
  have hS : Integrable S P := integrable_finsetSum _ (fun i _=>hI i)
  have hexpect : (∫ x,S x ∂P)=((n:ℝ)+1)*(μ.prod (finiteIID μ n)).real (prefixGood μ γ n) := by
    dsimp only [S]
    rw [integral_finsetSum _ (fun i _=>hI i)]
    have h_ind (i : Fin (n+1)) :
        (∫ x, (A i).indicator (1 : (Fin (n+1)→K)→ℝ) x ∂P) = P.real (A i) :=
      integral_indicator_one (coordinateGood_measurable μ γ n i)
    simp_rw [h_ind]
    change (∑ i:Fin (n+1),(finiteIID μ (n+1)).real (coordinateGood μ γ n i))=_
    simp_rw [coordinateGood_prob μ γ n]
    simp [Nat.cast_add,nsmul_eq_mul]
  by_contra h
  have hbound (x : Fin (n+1)→K) : S x≤ c*((n:ℝ)+1) := by
    rw [hc]
    apply le_of_lt
    apply lt_of_not_ge
    intro hg
    exact h ⟨x,good x,hg,fun i hi=>(Finset.mem_filter.mp hi).2⟩
  have hm := integral_mono hS (integrable_const (c*((n:ℝ)+1))) hbound
  rw [hexpect,integral_const] at hm
  have hu : P.real Set.univ=1 := by simp [P,measureReal_def]
  rw [hu,one_smul] at hm
  have hpos : 0<(n:ℝ)+1 := by positivity
  nlinarith [mul_pos (sub_pos.mpr hp) hpos]

/-- For every large n one actual configuration of n roots has almost all
labels separated exponentially and with a positive leave-one-out log sum.
All integrability is rowwise a.e.; no uniform bound, nonatom-density
assumption, or finite variance is imposed. -/
theorem positiveLaw_many_empirical {μ : Measure K} {ε : ℝ}
    (hpos : PositiveLaw μ ε) (hε : 0<ε) (hε1 : ε<1/2) :
    ∃ γ:ℝ, 0<γ ∧ ∀ᶠ n:ℕ in atTop, ∃ (x:Fin n→K) (good:Finset (Fin n)),
      ((1-2*ε)*n:ℝ)≤(good.card:ℝ) ∧
      (∀ i∈good,∀ j:Fin n,j≠i → Real.exp (-(γ/16)*(n:ℝ)) < dist (x i) (x j)) ∧
      (∀ i∈good,γ*((n-1:ℕ):ℝ)/2≤∑ j∈Finset.univ.erase i,logKernel (x i) (x j)) := by
  obtain ⟨hprob,hatoms,hrows,γ,hγ,hgood⟩:=hpos
  letI : IsProbabilityMeasure μ := hprob
  letI : NullSingletonClass μ := hatoms
  have lim := finiteGood_tendsto μ hrows hγ
  have hgood' : 1-2*ε<μ.real (goodAnchors μ γ) := by change 1-ε<μ.real (goodAnchors μ γ) at hgood; linarith
  obtain ⟨N,hN⟩:=eventually_atTop.1 (lim.eventually_const_lt hgood')
  refine ⟨γ,hγ,eventually_atTop.2 ⟨N+1,?_⟩⟩
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨x,good,hsize,h⟩:=exists_many_coordinates μ γ (1-2*ε) m (hN m (by omega))
  refine ⟨x,good,by simpa using hsize,?_,?_⟩
  · intro i hi j hj
    simpa using (coordinateGood_bounds μ γ m i x (h i hi)).1 j hj
  · intro i hi
    simpa using (coordinateGood_bounds μ γ m i x (h i hi)).2

end GHRAOne
