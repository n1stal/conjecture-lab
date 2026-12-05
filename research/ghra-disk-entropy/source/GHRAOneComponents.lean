module
public import GHRAOneBase
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace GHRAOne
open Set Polynomial Filter Bornology
open scoped BigOperators Classical Topology

variable {K : Set ℂ}

theorem lemniscate_isOpen (p : Polynomial ℂ) :
    IsOpen (lemniscate p) :=
  isOpen_lt p.continuous.norm continuous_const

theorem lemniscate_root_mem {p : Polynomial ℂ} {z : ℂ}
    (hz : p.eval z = 0) : z ∈ lemniscate p := by
  simp [lemniscate, hz]

/-- The ordinary polynomial's open unit sublevel is bounded in positive degree,
by properness of its complex evaluation map. -/
theorem lemniscate_isBounded {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    IsBounded (lemniscate p) := by
  have hdeg : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hp)]
    exact_mod_cast hp
  have hcompact : IsCompact (p.eval ⁻¹' Metric.closedBall (0 : ℂ) 1) :=
    (p.isProperMap_eval hdeg).isCompact_preimage (isCompact_closedBall _ _)
  apply hcompact.isBounded.subset
  intro z hz
  have hz' : ‖p.eval z‖ < 1 := hz
  change dist (p.eval z) 0 ≤ 1
  simpa only [dist_zero_right] using hz'.le

/-- Open components of a complex open sublevel, by the connected metric
balls in the complex plane. -/
theorem lemniscate_component_isOpen (p : Polynomial ℂ) (z : ℂ) :
    IsOpen (connectedComponentIn (lemniscate p) z) := by
  apply Metric.isOpen_iff.mpr
  intro w hw
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (lemniscate_isOpen p) w
    (connectedComponentIn_subset _ _ hw)
  refine ⟨r,hr,?_⟩
  rw [connectedComponentIn_eq hw]
  exact (convex_ball w r).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self hr) hball

/-- Because the complex plane is locally connected, a component of the open
sublevel is open relative to the plane. Its frontier cannot lie in that sublevel. -/
theorem component_frontier_outside (p : Polynomial ℂ) (z : ℂ) :
    frontier (connectedComponentIn (lemniscate p) z) ⊆ (lemniscate p)ᶜ := by
  intro w hw
  let S := lemniscate p
  let U := connectedComponentIn S z
  have hU : IsOpen U := lemniscate_component_isOpen p z
  change w ∈ frontier U at hw
  rw [hU.frontier_eq] at hw
  change w ∉ S
  intro hwS
  have hV : IsOpen (connectedComponentIn S w) :=
    lemniscate_component_isOpen p w
  have hwV : w ∈ connectedComponentIn S w := mem_connectedComponentIn hwS
  obtain ⟨v,hv⟩ := mem_closure_iff_nhds.mp hw.1 _
    (hV.mem_nhds hwV)
  have hvU : v ∈ connectedComponentIn S z := hv.2
  have he : U = connectedComponentIn S w :=
    (connectedComponentIn_eq hvU).trans (connectedComponentIn_eq hv.1).symm
  exact hw.2 (he.symm ▸ hwV)

/-- Each actual component of the open polynomial lemniscate contains a
literal root. Otherwise the reciprocal has norm at most one on the
frontier, contradicting the complex maximum modulus principle inside. -/
theorem component_contains_root {p : Polynomial ℂ}
    (hp : 0 < p.natDegree) {z : ℂ} (hz : z ∈ lemniscate p) :
    ∃ w ∈ connectedComponentIn (lemniscate p) z, p.eval w = 0 := by
  let U := connectedComponentIn (lemniscate p) z
  have hU : IsOpen U := lemniscate_component_isOpen p z
  have hsub : U ⊆ lemniscate p := connectedComponentIn_subset _ _
  have hzU : z ∈ U := mem_connectedComponentIn hz
  change ∃ w ∈ U, p.eval w = 0
  by_contra h
  have hno : ∀ w ∈ U, p.eval w ≠ 0 := by
    intro w hw he
    exact h ⟨w,hw,he⟩
  have hbd : ∀ w ∈ frontier U, 1 ≤ ‖p.eval w‖ := by
    intro w hw
    have hout : w ∉ lemniscate p := component_frontier_outside p z hw
    exact le_of_not_gt hout
  have hnz : ∀ w ∈ closure U, p.eval w ≠ 0 := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact hno w hwU
    · have hwF : w ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hw,hwU⟩
      intro he
      have hh := hbd w hwF
      rw [he,norm_zero] at hh
      exact (not_le.mpr zero_lt_one) hh
  have hd : DifferentiableOn ℂ (fun w : ℂ => (p.eval w)⁻¹) (closure U) :=
    fun w hw => (p.differentiableAt.inv (hnz w hw)).differentiableWithinAt
  have hbound : ∀ w ∈ frontier U, ‖(p.eval w)⁻¹‖ ≤ 1 := by
    intro w hw
    rw [norm_inv]
    exact (inv_le_one₀ (zero_lt_one.trans_le (hbd w hw))).mpr (hbd w hw)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((lemniscate_isBounded hp).subset hsub) hd.diffContOnCl hbound
    (subset_closure hzU)
  have hlt : 1 < ‖(p.eval z)⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (hnz z (subset_closure hzU)))).mpr hz
  exact (not_le.mpr hlt) hmax

/-- The component family is literally the image of the finite set of
individual roots under the actual connected-component map. The degree-zero
monic case is included: the constant one has empty open unit sublevel. -/
theorem componentFamily_root_image {p : Polynomial ℂ} (hp : p.Monic) :
    componentFamily p =
      (fun z : ℂ => connectedComponentIn (lemniscate p) z) ''
        (p.roots.toFinset : Set ℂ) := by
  classical
  by_cases hdeg : 0 < p.natDegree
  · ext U
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨w,hw,he⟩ := component_contains_root hdeg hz
      refine ⟨w, ?_, (connectedComponentIn_eq hw).symm⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp.ne_zero).mpr he)
    · rintro ⟨w,hw,rfl⟩
      have hw' : w ∈ p.roots.toFinset := hw
      have he : p.eval w = 0 :=
        (Polynomial.mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp hw')
      exact ⟨w,lemniscate_root_mem he,rfl⟩
  · have h1 : p = 1 := hp.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos hdeg)
    subst p
    simp [componentFamily, lemniscate]

theorem componentFamily_finite {p : Polynomial ℂ} (hp : p.Monic) :
    (componentFamily p).Finite := by
  classical
  rw [componentFamily_root_image hp]
  exact p.roots.toFinset.finite_toSet.image _

theorem componentCount_le_degree {p : Polynomial ℂ} (hp : p.Monic) :
    componentCount p ≤ p.natDegree := by
  classical
  rw [componentCount, componentFamily_root_image hp]
  calc
    _ ≤ (p.roots.toFinset : Set ℂ).ncard :=
      Set.ncard_image_le p.roots.toFinset.finite_toSet
    _ ≤ p.roots.card := by
      rw [Set.ncard_coe_finset]
      exact Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' p

/-- The ordinary monic polynomial with the indexed sample as its roots.
Repetitions of sample labels are allowed and counted with multiplicity. -/
def rootPolynomial {n : ℕ} (x : Fin n → K) : Polynomial ℂ :=
  ∏ i : Fin n, (X - C (x i : ℂ))

theorem rootPolynomial_monic {n : ℕ} (x : Fin n → K) :
    (rootPolynomial x).Monic :=
  Polynomial.monic_prod_X_sub_C (fun i : Fin n => (x i : ℂ)) Finset.univ

theorem rootPolynomial_degree {n : ℕ} (x : Fin n → K) :
    (rootPolynomial x).natDegree = n := by
  unfold rootPolynomial
  rw [Polynomial.natDegree_prod_of_monic
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n => (X - C (x i : ℂ) : Polynomial ℂ))
    (h := fun i _ => Polynomial.monic_X_sub_C (x i : ℂ))]
  simp

theorem rootPolynomial_eval {n : ℕ} (x : Fin n → K) (z : ℂ) :
    (rootPolynomial x).eval z = ∏ i : Fin n, (z - (x i : ℂ)) := by
  simp only [rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

theorem rootPolynomial_norm_eval {n : ℕ} (x : Fin n → K) (z : ℂ) :
    ‖(rootPolynomial x).eval z‖ = ∏ i : Fin n, dist z (x i : ℂ) := by
  rw [rootPolynomial_eval, norm_prod]
  simp only [dist_eq_norm]

theorem rootPolynomial_eval_zero {n : ℕ} (x : Fin n → K) (i : Fin n) :
    (rootPolynomial x).eval (x i : ℂ) = 0 := by
  rw [rootPolynomial_eval]
  exact Finset.prod_eq_zero_iff.mpr ⟨i,Finset.mem_univ _,sub_self _⟩

theorem rootPolynomial_admissible {n : ℕ} (x : Fin n → K) :
    admissible K n (rootPolynomial x) := by
  refine ⟨rootPolynomial_monic x, rootPolynomial_degree x, ?_⟩
  intro z hz
  rw [rootPolynomial_eval] at hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [sub_eq_zero.mp hi]
  exact (x i).property

/-- Distinct good labels certify distinct actual components. An isolated
root cannot share a component with another root outside its circle,
by continuity of distance on a preconnected set. -/
theorem isolated_roots_component_lower {n : ℕ} (x : Fin n → K)
    (good : Finset (Fin n)) (r : ℝ) (hr : 0 < r)
    (hsep : ∀ i ∈ good, ∀ j : Fin n, j ≠ i → r < dist (x i) (x j))
    (hcircle : ∀ i ∈ good, ∀ z : ℂ, dist z (x i : ℂ) = r →
      1 ≤ ∏ j : Fin n, dist z (x j : ℂ)) :
    good.card ≤ componentCount (rootPolynomial x) := by
  classical
  let p := rootPolynomial x
  let A : Fin n → Set ℂ := fun i => connectedComponentIn (lemniscate p) (x i : ℂ)
  have hmem (i : Fin n) : (x i : ℂ) ∈ lemniscate p :=
    lemniscate_root_mem (rootPolynomial_eval_zero x i)
  have hinj : Set.InjOn A (good : Set (Fin n)) := by
    intro i hi j hj he
    by_contra hne
    have hiA : (x i : ℂ) ∈ A i := mem_connectedComponentIn (hmem i)
    have hjA : (x j : ℂ) ∈ A i := he.symm ▸ (mem_connectedComponentIn (hmem j) :
      (x j : ℂ) ∈ A j)
    have hdist : r < dist (x j : ℂ) (x i : ℂ) := by
      rw [dist_comm]
      exact hsep i hi j (Ne.symm hne)
    have hpre : IsPreconnected (A i) := isPreconnected_connectedComponentIn
    have hIV := hpre.intermediate_value hiA hjA
      (f := fun z : ℂ => dist z (x i : ℂ))
      (continuous_id.dist continuous_const).continuousOn
    have hrI : r ∈ Icc (dist (x i : ℂ) (x i : ℂ)) (dist (x j : ℂ) (x i : ℂ)) :=
      ⟨by rw [dist_self]; exact hr.le, hdist.le⟩
    obtain ⟨z,hz,hzr⟩ := hIV hrI
    have hz' : z ∈ lemniscate p := connectedComponentIn_subset _ _ hz
    have hl : ‖p.eval z‖ < 1 := hz'
    have hu := hcircle i hi z hzr
    have heval : ‖p.eval z‖ = ∏ j : Fin n, dist z (x j : ℂ) :=
      rootPolynomial_norm_eval x z
    exact (not_le.mpr hl) (heval.symm ▸ hu)
  have hmaps : ∀ i ∈ (good : Set (Fin n)), A i ∈ componentFamily p :=
    fun i _ => ⟨(x i : ℂ),hmem i,rfl⟩
  have hcount := Set.ncard_le_ncard_of_injOn A hmaps hinj
    (componentFamily_finite (rootPolynomial_monic x))
  simpa only [componentCount, p, Set.ncard_coe_finset] using hcount

private theorem componentValues_bounded (K : Set ℂ) (n : ℕ) :
    BddAbove {m : ℕ | ∃ p : Polynomial ℂ, admissible K n p ∧ componentCount p = m} := by
  refine ⟨n, ?_⟩
  rintro m ⟨p,hp,rfl⟩
  exact (componentCount_le_degree hp.1).trans_eq hp.2.1

private theorem componentValues_nonempty (hne : K.Nonempty) (n : ℕ) :
    {m : ℕ | ∃ p : Polynomial ℂ, admissible K n p ∧ componentCount p = m}.Nonempty := by
  obtain ⟨z,hz⟩ := hne
  let x : Fin n → K := fun _ => ⟨z,hz⟩
  exact ⟨componentCount (rootPolynomial x), rootPolynomial x,
    rootPolynomial_admissible x, rfl⟩

/-- The maximum in the definition is attained, not merely a supremum of
possibly unrealizable integer component counts. -/
theorem maxComponentCount_attained (hne : K.Nonempty) (n : ℕ) :
    ∃ p : Polynomial ℂ, admissible K n p ∧
      componentCount p = maxComponentCount K n :=
  Nat.sSup_mem (componentValues_nonempty hne n) (componentValues_bounded K n)

theorem maxComponentCount_le (hne : K.Nonempty) (n : ℕ) :
    maxComponentCount K n ≤ n := by
  obtain ⟨p,hp,he⟩ := maxComponentCount_attained hne n
  rw [←he, ←hp.2.1]
  exact componentCount_le_degree hp.1

theorem componentCount_le_max {n : ℕ} {p : Polynomial ℂ}
    (hp : admissible K n p) : componentCount p ≤ maxComponentCount K n :=
  le_csSup (componentValues_bounded K n) ⟨p,hp,rfl⟩

end GHRAOne
