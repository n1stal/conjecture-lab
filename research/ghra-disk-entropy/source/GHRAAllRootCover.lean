module
public import GHRAAllPotential
public import GHRAOneComponents
public import GHRAOneFekete
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Finset Polynomial
open scoped BigOperators Classical Topology ENNReal

variable {K : Set ℂ}

/-- Every actual admissible polynomial is the indexed product of its
complex roots counted with multiplicity. The index has exactly the
actual degree, not merely the number of distinct roots. -/
theorem admissible_rootTuple {n : ℕ} {p : Polynomial ℂ}
    (hp : admissible K (n+2) p) :
    ∃ x : Fin (n+2) → K, rootPolynomial x = p := by
  classical
  have hs : p.Splits := IsAlgClosed.splits p
  let l := p.roots.toList
  have hlen : l.length = n+2 := by
    rw [show l.length = p.roots.card from Multiset.length_toList _,
      ← hs.natDegree_eq_card_roots, hp.2.1]
  let v : Fin (n+2) → ℂ := fun i => l.get (Fin.cast hlen.symm i)
  have hmem (i : Fin (n+2)) : v i ∈ p.roots :=
    Multiset.mem_toList.mp (List.get_mem l _)
  let x : Fin (n+2) → K := fun i =>
    ⟨v i, hp.2.2 _ ((Polynomial.mem_roots hp.1.ne_zero).mp (hmem i))⟩
  have hl : List.ofFn v = l := by
    dsimp only [v]
    rw [←List.ofFn_congr hlen (List.get l), List.ofFn_get]
  refine ⟨x,?_⟩
  calc
    rootPolynomial x = ∏ i : Fin (n+2), (X-C (v i)) := rfl
    _ = (List.ofFn (fun i : Fin (n+2) => (X-C (v i) : Polynomial ℂ))).prod :=
      (List.prod_ofFn).symm
    _ = (l.map (fun z : ℂ => (X-C z : Polynomial ℂ))).prod := by
      rw [List.ofFn_comp' v (fun z : ℂ => (X-C z : Polynomial ℂ)), hl]
    _ = (p.roots.map (fun z : ℂ => (X-C z : Polynomial ℂ))).prod := by
      rw [←Multiset.coe_toList p.roots]
      rfl
    _ = p := (hs.eq_prod_roots_of_monic hp.1).symm

/-- A negative truncated empirical potential at a root-space point
certifies an ambient open disk lying in the actual strict lemniscate.
The estimate retains every indexed root, including repetitions. -/
theorem negative_trunc_disk {n : ℕ} (x : Fin (n+2)→K) (a : K) (R : ℕ)
    {η : ℝ} (hη : 0<η)
    (hneg : truncPotential (empirical n x : Measure K) R a < -η) :
    Metric.ball (a:ℂ) (Real.exp (-(R:ℝ))*η/2) ⊆ lemniscate (rootPolynomial x) := by
  classical
  let e := Real.exp (-(R:ℝ))
  let d : Fin (n+2) → ℝ := fun i => max (dist a (x i)) e
  have he : 0 < e := Real.exp_pos _
  have hd (i : Fin (n+2)) : 0 < d i := he.trans_le (le_max_right _ _)
  have hN : 0 < (n:ℝ)+2 := by positivity
  have hsum : (∑ i : Fin (n+2), Real.log (d i)) < -η*((n:ℝ)+2) := by
    unfold truncPotential at hneg
    rw [empirical_integral] at hneg
    change (1/((n:ℝ)+2))*(∑ i : Fin (n+2),Real.log (d i)) < -η at hneg
    rw [one_div,←div_eq_inv_mul] at hneg
    exact (div_lt_iff₀ hN).mp hneg
  intro z hz
  have hz' : dist z (a:ℂ)<e*η/2 := hz
  let t : ℝ := 1+η/2
  have ht : 0<t := by dsimp [t]; linarith
  have hdist (i : Fin (n+2)) : dist z (x i:ℂ) ≤ t*d i := by
    have htri := dist_triangle z (a:ℂ) (x i:ℂ)
    have hda : dist (a:ℂ) (x i:ℂ) ≤ d i := le_max_left _ _
    have hed : e ≤ d i := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_right hed (show 0≤η/2 by positivity)
    dsimp [t]
    nlinarith [htri,hda,hz',hm]
  have hlogt : Real.log t ≤ η/2 := by
    have h := Real.log_le_sub_one_of_pos ht
    dsimp [t] at h
    linarith
  have hlogmul (i : Fin (n+2)) : Real.log (t*d i) = Real.log t + Real.log (d i) :=
    Real.log_mul ht.ne' (hd i).ne'
  have hlogprod : Real.log (∏ i : Fin (n+2), t*d i) < 0 := by
    rw [Real.log_prod (fun i _=>(mul_pos ht (hd i)).ne')]
    simp_rw [hlogmul]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    have hm := mul_le_mul_of_nonneg_left hlogt hN.le
    nlinarith [hsum,hm,mul_pos hN (show 0<η/2 by positivity)]
  have hprodpos : 0 < ∏ i : Fin (n+2), t*d i :=
    Finset.prod_pos (fun i _=>mul_pos ht (hd i))
  have hprodlt := (Real.log_neg_iff hprodpos).mp hlogprod
  change ‖(rootPolynomial x).eval z‖ < 1
  rw [rootPolynomial_norm_eval]
  exact lt_of_le_of_lt (Finset.prod_le_prod₀ (fun i _=>dist_nonneg)
    (fun i _=>hdist i)) hprodlt

/-- The mass of the complement of a measurable set under the genuine
empirical law is exactly the proportion of indexed roots outside it. -/
theorem empirical_bad_card {n : ℕ} (x : Fin (n+2)→K) (O : Set K)
    (hO : MeasurableSet O) :
    ((Finset.univ.filter fun i : Fin (n+2) => x i ∉ O).card : ℝ) =
      ((n:ℝ)+2)*(1-(empirical n x : Measure K).real O) := by
  classical
  let ν : Measure K := empirical n x
  letI : IsProbabilityMeasure ν := inferInstance
  let bad : Finset (Fin (n+2)) := Finset.univ.filter (fun i=>x i∉O)
  have hsum : ∑ i : Fin (n+2), (Oᶜ).indicator (1 : K→ℝ) (x i) = (bad.card:ℝ) := by
    unfold bad
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i∈O <;> simp [Set.indicator,hi]
  have hI := empirical_integral n x ((Oᶜ).indicator (1:K→ℝ))
  rw [integral_indicator_one hO.compl,hsum,one_div,←div_eq_inv_mul] at hI
  have hN : 0<(n:ℝ)+2 := by positivity
  have hcard : ν.real Oᶜ * ((n:ℝ)+2) = (bad.card:ℝ) :=
    (eq_div_iff hN.ne').mp hI
  have hcomp := measureReal_add_measureReal_compl (μ:=ν) hO
  rw [probReal_univ] at hcomp
  change (bad.card:ℝ) = ((n:ℝ)+2)*(1-ν.real O)
  nlinarith only [hcard,
    congrArg (fun v : ℝ => ((n:ℝ)+2)*v) hcomp]

/-- Charge components meeting a finite cover of negative disks to a
cover label, and all other components to at least one indexed root
outside the cover. Every component and polynomial is the actual one. -/
theorem componentCount_cover_le {n : ℕ} (x : Fin (n+2)→K) {m : ℕ}
    (a : Fin m→K) (r : Fin m→ℝ)
    (hball : ∀ i, Metric.ball (a i:ℂ) (r i) ⊆ lemniscate (rootPolynomial x)) :
    (componentCount (rootPolynomial x):ℝ) ≤ (m:ℝ)+((n:ℝ)+2)*
      (1-(empirical n x : Measure K).real (⋃ i, Metric.ball (a i) (r i))) := by
  classical
  let p := rootPolynomial x
  let O : Set K := ⋃ i, Metric.ball (a i) (r i)
  let bad : Finset (Fin (n+2)) := Finset.univ.filter (fun i=>x i∉O)
  let A : Fin m→Set ℂ := fun i=>connectedComponentIn (lemniscate p) (a i:ℂ)
  let C : Fin (n+2)→Set ℂ := fun j=>connectedComponentIn (lemniscate p) (x j:ℂ)
  let T := (A '' (Set.univ : Set (Fin m))) ∪ (C '' (bad : Set (Fin (n+2))))
  have hsub : componentFamily p ⊆ T := by
    rintro _ ⟨z,hz,rfl⟩
    have hn : 0<p.natDegree := by
      rw [show p.natDegree=n+2 from rootPolynomial_degree x]
      omega
    obtain ⟨w,hw,hw0⟩ := component_contains_root hn hz
    change (rootPolynomial x).eval w=0 at hw0
    rw [rootPolynomial_eval] at hw0
    obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp hw0
    have he : w=(x j:ℂ) := sub_eq_zero.mp hj
    rw [he] at hw
    have hC : connectedComponentIn (lemniscate p) z = C j :=
      connectedComponentIn_eq hw
    by_cases hin : x j∈O
    · obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hin
      have hi' : (x j:ℂ)∈Metric.ball (a i:ℂ) (r i) := hi
      have hri : 0<r i := dist_nonneg.trans_lt hi'
      have hcen : (a i:ℂ)∈Metric.ball (a i:ℂ) (r i) :=
        Metric.mem_ball_self hri
      have hbel := (convex_ball (a i:ℂ) (r i)).isPreconnected.subset_connectedComponentIn
        hcen (hball i) hi'
      exact Or.inl ⟨i,Set.mem_univ i,(connectedComponentIn_eq hbel).trans hC.symm⟩
    · have hjbad : j∈bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hin⟩
      exact Or.inr ⟨j,hjbad,hC.symm⟩
  have hfinite : T.Finite :=
    (Set.finite_univ.image A).union (bad.finite_toSet.image C)
  have hAcard : (A '' (Set.univ : Set (Fin m))).ncard ≤ m := by
    calc
      _ ≤ (Set.univ : Set (Fin m)).ncard := Set.ncard_image_le Set.finite_univ
      _ = m := by simp
  have hCcard : (C '' (bad : Set (Fin (n+2)))).ncard ≤ bad.card := by
    simpa only [Set.ncard_coe_finset] using
      (Set.ncard_image_le (f:=C) bad.finite_toSet)
  have hcnt : componentCount p ≤ m+bad.card := by
    unfold componentCount
    apply (Set.ncard_le_ncard hsub hfinite).trans
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hAcard hCcard)
  have hOpen : IsOpen O := by
    unfold O
    exact isOpen_iUnion (fun i => (show IsOpen (Metric.ball (a i) (r i)) from Metric.isOpen_ball))
  have hO : MeasurableSet O := hOpen.measurableSet
  have hbad : (bad.card:ℝ) = ((n:ℝ)+2)*(1-(empirical n x : Measure K).real O) :=
    empirical_bad_card x O hO
  change (componentCount p:ℝ) ≤ (m:ℝ)+((n:ℝ)+2)*(1-(empirical n x : Measure K).real O)
  rw [←hbad,←Nat.cast_add]
  exact_mod_cast hcnt

end GHRAOne
