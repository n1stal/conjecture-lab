module
public import ES1976GapBase
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open scoped BigOperators SimpleGraph
open Finset Filter

namespace ErdosSimonovits1976

/-- In a K_{t,q}-free actual graph, a t-set has fewer than q common neighbors. -/
private theorem common_neighbor_card_lt {n t q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : (KB t q).Free G) (S : Finset (Fin n))
    (hS : S.card = t) :
    (Finset.univ.filter (fun v => S ⊆ G.neighborFinset v)).card < q := by
  classical
  by_contra! h
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq h
  have hComplete : G.IsCompleteBetween (S : Set (Fin n)) (R : Set (Fin n)) := by
    intro u hu v hv
    have hv' : v ∈ Finset.univ.filter (fun v => S ⊆ G.neighborFinset v) :=
      hR hv
    have hs : S ⊆ G.neighborFinset v := (Finset.mem_filter.mp hv').2
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (hs hu)
    exact hadj.symm
  apply hG
  change completeBipartiteGraph (Fin t) (Fin q) ⊑ G
  exact SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
    ⟨S, R, by simpa only [Fintype.card_fin] using hS,
      by simpa only [Fintype.card_fin] using hRc, hComplete⟩

/-- Count t-subsets of neighbor sets in two ways, with no bipartite host
assumption. All incidences and degrees are those of the actual graph. -/
private theorem choose_degree_sum_le {n t q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : (KB t q).Free G) :
    (∑ v : Fin n, Nat.choose (G.degree v) t) ≤ q * n^t := by
  classical
  let T : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard t
  have hfilter (v : Fin n) :
      T.filter (fun S => S ⊆ G.neighborFinset v) =
        (G.neighborFinset v).powersetCard t := by
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hc⟩, h⟩
      exact ⟨h, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨⟨Finset.subset_univ _, hc⟩, h⟩
  calc
    _ = ∑ v : Fin n, (T.filter (fun S => S ⊆ G.neighborFinset v)).card := by
      apply Finset.sum_congr rfl
      intro v _
      rw [hfilter, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    _ = ∑ v : Fin n, ∑ S ∈ T, if S ⊆ G.neighborFinset v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      simp
    _ = ∑ S ∈ T, ∑ v : Fin n, if S ⊆ G.neighborFinset v then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ S ∈ T, (Finset.univ.filter (fun v => S ⊆ G.neighborFinset v)).card := by
      apply Finset.sum_congr rfl
      intro S _
      simp
    _ ≤ ∑ _S ∈ T, q := by
      apply Finset.sum_le_sum
      intro S hS
      have hc : S.card = t := (Finset.mem_powersetCard.mp hS).2
      exact (common_neighbor_card_lt G hG S hc).le
    _ = T.card * q := by simp
    _ = n.choose t * q := by simp [T]
    _ ≤ n^t * q := Nat.mul_le_mul_right q (Nat.choose_le_pow n t)
    _ = q * n^t := Nat.mul_comm _ _

/-- Degree moments are controlled by binomial coefficients with a universal
small-degree error, via the descending factorial lower bound. -/
private theorem degree_power_le (d t : ℕ) :
    d^t ≤ (2*t)^t + (2^t * t.factorial) * d.choose t := by
  by_cases hd : d ≤ 2*t
  · have h := Nat.pow_le_pow_left hd t
    omega
  · have hd' : d ≤ 2*(d+1-t) := by omega
    have h₁ := Nat.pow_le_pow_left hd' t
    rw [mul_pow] at h₁
    have h₂ := Nat.pow_sub_le_descFactorial d t
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h₂
    have h₃ : d^t ≤ (2^t * t.factorial) * d.choose t := by
      calc
        _ ≤ 2^t * (d+1-t)^t := h₁
        _ ≤ 2^t * (t.factorial * d.choose t) := Nat.mul_le_mul_left _ h₂
        _ = _ := by rw [mul_assoc]
    omega

private def kstCoeff (t q : ℕ) : ℕ :=
  (2*t)^t + (2^t * t.factorial) * q

/-- Exact degree moment estimate using the preceding incidence count. -/
private theorem degree_moment_le {n t q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : (KB t q).Free G) (hn : 1≤n) (ht : 1≤t) :
    (∑ v : Fin n, (G.degree v)^t) ≤ kstCoeff t q * n^t := by
  classical
  have hnp : n ≤ n^t := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<n) ht
  calc
    _ ≤ ∑ v : Fin n, ((2*t)^t + (2^t * t.factorial) * (G.degree v).choose t) :=
      Finset.sum_le_sum fun v _ => degree_power_le (G.degree v) t
    _ = n*(2*t)^t + (2^t * t.factorial)*(∑ v : Fin n, (G.degree v).choose t) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Finset.mul_sum]
    _ ≤ n^t*(2*t)^t + (2^t * t.factorial)*(q*n^t) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hnp)
        (Nat.mul_le_mul_left _ (choose_degree_sum_le G hG))
    _ = kstCoeff t q * n^t := by unfold kstCoeff; ring

/-- Integer-power Jensen and the degree-sum identity give a moment
bound for the genuine number of edges of any K_{t,q}-free graph. -/
private theorem edges_power_le {n t q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : (KB t q).Free G) (hn : 1≤n) (ht : 1≤t) :
    G.edgeFinset.card^t ≤ kstCoeff t q * n^(2*t-1) := by
  have hd : G.edgeFinset.card ≤ ∑ v : Fin n, G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  have ht' : t-1+1=t := by omega
  have hJ : (∑ v : Fin n, G.degree v)^t ≤
      n^(t-1)*(∑ v : Fin n, (G.degree v)^t) := by
    have h := pow_sum_le_card_mul_sum_pow
      (α := ℕ) (s := (Finset.univ : Finset (Fin n)))
      (f := fun v : Fin n => G.degree v)
      (by intro v hv; exact Nat.zero_le _) (t-1)
    simpa only [ht', Finset.card_univ, Fintype.card_fin, Nat.cast_id] using h
  calc
    _ ≤ (∑ v : Fin n, G.degree v)^t := Nat.pow_le_pow_left hd t
    _ ≤ n^(t-1)*(∑ v : Fin n, (G.degree v)^t) := hJ
    _ ≤ n^(t-1)*(kstCoeff t q * n^t) := Nat.mul_le_mul_left _
      (degree_moment_le G hG hn ht)
    _ = kstCoeff t q * n^(2*t-1) := by
      rw [show 2*t-1 = (t-1)+t by omega, pow_add]
      ring

private theorem kst_graph_bound {n t q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : (KB t q).Free G) (hn : 1≤n) (ht : 1≤t) :
    (G.edgeFinset.card : ℝ) ≤ (kstCoeff t q : ℝ)^((t:ℝ)⁻¹) *
      (n:ℝ)^(2-1/(t:ℝ)) := by
  have hp : (G.edgeFinset.card:ℝ)^t ≤
      (kstCoeff t q:ℝ)*(n:ℝ)^(2*t-1) := by
    exact_mod_cast edges_power_le G hG hn ht
  have ht0 : t≠0 := by omega
  have htR : (t:ℝ)≠0 := by exact_mod_cast ht0
  have hroot := Real.rpow_le_rpow (by positivity :
    0≤(G.edgeFinset.card:ℝ)^t) hp (by positivity : 0≤(t:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity : 0≤(G.edgeFinset.card:ℝ)) ht0,
    Real.mul_rpow (by positivity : 0≤(kstCoeff t q:ℝ))
      (by positivity : 0≤(n:ℝ)^(2*t-1)),
    ← Real.rpow_natCast (n:ℝ) (2*t-1),
    ← Real.rpow_mul (by positivity : 0≤(n:ℝ))] at hroot
  have hexp : (((2*t-1:ℕ):ℝ)*(t:ℝ)⁻¹) = 2-1/(t:ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1≤2*t)]
    field_simp [htR]
  rwa [hexp] at hroot

/-- Self-contained Kővári–Sós–Turán upper exponent for ordinary native
SimpleGraph containment (no bipartite host quantifier). -/
theorem bipartite_ex_upper (t q : ℕ) (ht : 2≤t) (hq : t≤q) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.extremalNumber n (KB t q) : ℝ) ≤
        C * (n:ℝ)^(2-1/(t:ℝ)) := by
  have ht0 : 0<t := by omega
  have hq0 : 0<q := ht0.trans_le hq
  let C : ℝ := (kstCoeff t q : ℝ)^((t:ℝ)⁻¹)
  have hC : 0<C := by
    dsimp [C, kstCoeff]
    positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnonneg : 0≤C*(n:ℝ)^(2-1/(t:ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
  have h : (SimpleGraph.extremalNumber (Fintype.card (Fin n)) (KB t q) : ℝ) ≤
      C*(n:ℝ)^(2-1/(t:ℝ)) := by
    apply (SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin n) (KB t q) hnonneg).2
    intro G inst hG
    exact kst_graph_bound G hG hn (by omega)
  simpa only [Fintype.card_fin] using h

end ErdosSimonovits1976
