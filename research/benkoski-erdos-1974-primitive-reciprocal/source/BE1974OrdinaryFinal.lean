module
public import BE1974OrdinaryTail
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators

lemma rough_primitive_gt {T u : ℕ} (hu : SquarefreeBad u)
    (hrough : ∀p∈u.primeFactors,T<p) : T<u := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (primitiveBad_gt_one hu.2)
  exact (hrough p hp).trans_le (Nat.le_of_dvd hu.2.1 (Nat.dvd_of_mem_primeFactors hp))

lemma ordinary_rough_mass_n (T n : ℕ) :
    ∃ U : Finset ℕ, (∀u∈U,SquarefreeBad u ∧ ∀p∈u.primeFactors,T<p) ∧
      (n:ℝ)/2≤∑u∈U,(u:ℝ)⁻¹ := by
  classical
  induction n with
  | zero =>
    exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨U,hU,hm⟩ := ih
    let T' := max T (U.sup id)
    obtain ⟨V,hV,hVm⟩ := ordinary_rough_tail T'
    have hd : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      have hle : u≤T' := (Finset.le_sup (f:=id) hu).trans
        (le_max_right _ _)
      exact (not_lt_of_ge hle) (rough_primitive_gt (hV u hv).1 (hV u hv).2)
    refine ⟨U∪V,?_,?_⟩
    · intro u hu
      rcases mem_union.mp hu with hu|hv
      · exact hU u hu
      · refine ⟨(hV u hv).1,?_⟩
        intro p hp
        exact (le_max_left T (U.sup id)).trans_lt ((hV u hv).2 p hp)
    · rw [Finset.sum_union hd]
      push_cast
      linarith

/-- Unbounded ordinary reciprocal mass even after excluding every prime
factor in an arbitrary fixed initial segment. -/
theorem ordinary_rough_reciprocal_unbounded (T : ℕ) (B : ℝ) :
    ∃ U : Finset ℕ, (∀u∈U,SquarefreeBad u ∧ ∀p∈u.primeFactors,T<p) ∧
      B<∑u∈U,(u:ℝ)⁻¹ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B)
  obtain ⟨U,hU,hm⟩ := ordinary_rough_mass_n T n
  refine ⟨U,hU,?_⟩
  linarith

private theorem ordinary_series_diverges_for (Q : ℕ→Prop)
    (hQ : ∀u,SquarefreeBad u → Q u) :
    ¬ Summable (fun u : {u : ℕ // Q u} => (u.val:ℝ)⁻¹) := by
  classical
  let f := fun u : {u : ℕ // Q u} => (u.val:ℝ)⁻¹
  intro hf
  obtain ⟨U,hU,hm⟩ := ordinary_rough_reciprocal_unbounded 0 (∑'u,f u)
  let mapU : ↑U ↪ {u : ℕ // Q u} :=
    ⟨fun u=>⟨u.val,hQ _ (hU _ u.property).1⟩,by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : {u : ℕ // Q u} => z.val) h⟩
  let V := U.attach.map mapU
  have hle : ∑u∈V,f u ≤ ∑'u,f u := hf.sum_le_tsum V (fun u hu=>by positivity)
  have he : ∑u∈V,f u = ∑u∈U,(u:ℝ)⁻¹ := by
    unfold V
    rw [Finset.sum_map]
    change (∑u∈U.attach,(u.val:ℝ)⁻¹)=_
    exact Finset.sum_attach U (fun u : ℕ=>(u:ℝ)⁻¹)
  rw [he] at hle
  exact (not_lt_of_ge hle) hm

/-- The stronger squarefree ordinary divergence. -/
theorem ordinary_squarefree_reciprocal_diverges :
    ¬ Summable (fun u : {u : ℕ // SquarefreeBad u} => (u.val:ℝ)⁻¹) :=
  ordinary_series_diverges_for SquarefreeBad (fun _ h=>h)

/-- Benkoski–Erdős 1974, p.620, original ordinary reciprocal-series
conjecture for the primitive failures of property P: false. This is
the distinct-divisor-subset-sum companion of Erdős problem 469. -/
theorem benkoski_erdos_1974_reciprocal_false :
    ¬ Summable (fun u : {u : ℕ // PrimitiveBad u} => (u.val:ℝ)⁻¹) :=
  ordinary_series_diverges_for PrimitiveBad (fun _ h=>h.2)

#print axioms ordinary_rough_tail
#print axioms ordinary_rough_reciprocal_unbounded
#print axioms ordinary_squarefree_reciprocal_diverges
#print axioms benkoski_erdos_1974_reciprocal_false

end BenkoskiErdos1974
