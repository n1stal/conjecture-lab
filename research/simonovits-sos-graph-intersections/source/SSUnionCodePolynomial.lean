module
public import SSGraphBase
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset Polynomial
open scoped Classical
abbrev CodeN (p : ℕ) := p ^ (p / 100000 + 1)
abbrev CodeS (p : ℕ) := p * 2 ^ p

noncomputable def witnessCoeffEquiv (p : ℕ) [Fact (Nat.Prime p)] :
    Fin (CodeN p) ≃ (Fin (p / 100000+1) → ZMod p) :=
  (Fintype.equivFinOfCardEq (by simp [CodeN,Fintype.card_fun,ZMod.card])).symm

noncomputable def codePoly (p : ℕ) [Fact (Nat.Prime p)] (i : Fin (CodeN p)) :
    Polynomial.degreeLT (ZMod p) (p/100000+1) :=
  (Polynomial.degreeLTEquiv (ZMod p) _).symm (witnessCoeffEquiv p i)

noncomputable def codeEval (p : ℕ) [Fact (Nat.Prime p)] (i : Fin (CodeN p)) (x:ZMod p) :
    ZMod p := (codePoly p i).val.eval x

theorem code_pair_collisions {p : ℕ} [Fact (Nat.Prime p)] {i j : Fin (CodeN p)} (hij : i ≠ j) :
    (univ.filter (fun x : ZMod p => codeEval p i x = codeEval p j x)).card ≤ p/100000 := by
  classical
  let f := codePoly p i
  let g := codePoly p j
  let d : Polynomial (ZMod p) := f.val - g.val
  have hne : d ≠ 0 := by
    intro h
    have hfg : f = g := Subtype.ext (sub_eq_zero.mp h)
    apply hij
    apply (witnessCoeffEquiv p).injective
    exact (Polynomial.degreeLTEquiv (ZMod p) _).symm.injective hfg
  have hmem : d ∈ Polynomial.degreeLT (ZMod p) (p/100000+1) :=
    Submodule.sub_mem _ f.property g.property
  have hdeg := (Polynomial.natDegree_lt_iff_degree_lt hne).2 (Polynomial.mem_degreeLT.mp hmem)
  calc
    _ ≤ d.roots.toFinset.card := by
      apply Finset.card_mono
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hne).mpr
      change (f.val-g.val).eval x = 0
      rw [Polynomial.eval_sub]
      exact sub_eq_zero.mpr he
    _ ≤ d.roots.card := Multiset.toFinset_card_le _
    _ ≤ d.natDegree := Polynomial.card_roots' d
    _ ≤ _ := by omega

noncomputable def codeBad {p : ℕ} [Fact (Nat.Prime p)] {ι : Type*} [Fintype ι]
    (v : ι → Fin (CodeN p)) : Finset (ZMod p) :=
  univ.filter (fun x => ¬Function.Injective (fun i => codeEval p (v i) x))

theorem code_bad_card {p : ℕ} [Fact (Nat.Prime p)] {ι : Type*} [Fintype ι]
    {v : ι → Fin (CodeN p)} (hv : Function.Injective v) :
    (codeBad v).card ≤ (Fintype.card ι)^2 * (p/100000) := by
  classical
  let pairs : Finset (ι × ι) := univ.filter (fun e => e.1 ≠ e.2)
  let coll : ι×ι → Finset (ZMod p) := fun e =>
    univ.filter (fun x => codeEval p (v e.1) x = codeEval p (v e.2) x)
  have hsubset : codeBad v ⊆ pairs.biUnion coll := by
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    change ¬∀ ⦃i j : ι⦄, codeEval p (v i) x = codeEval p (v j) x → i=j at hn
    push_neg at hn
    obtain ⟨i,j,he,hij⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j),by simpa [pairs] using hij,by simpa [coll] using he⟩
  calc
    _ ≤ _ := Finset.card_mono hsubset
    _ ≤ pairs.card * (p/100000) := Finset.card_biUnion_le_card_mul _ _ _ (by
      intro e he
      exact code_pair_collisions (hv.ne (mem_filter.mp he).2))
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      simpa [pow_two,Fintype.card_prod] using (Finset.card_le_univ pairs)
end SSGraphIntersections.UnionCounterexample
