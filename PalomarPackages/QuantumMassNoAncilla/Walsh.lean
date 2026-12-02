module
public import StateFactor
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
namespace NoAncilla
noncomputable section
open StateFactor

def bitSign (b : Bool) : ℝ := if b then -1 else 1

theorem bitSign_xor (a b : Bool) : bitSign (a ^^ b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

def walsh {n : ℕ} (q x : Bits n) : ℝ := ∏ i, bitSign (q i && x i)

theorem walsh_cons {n : ℕ} (a b : Bool) (q x : Bits n) :
    walsh (Fin.cons a q) (Fin.cons b x) = bitSign (a && b) * walsh q x := by
  rw [walsh, Fin.prod_univ_succ]
  simp [walsh]

theorem walsh_expansion (n : ℕ) (θ : Bits n → ℝ) :
    ∃ c : Bits n → ℝ, ∀ x, θ x = ∑ q, c q * walsh q x := by
  induction n with
  | zero =>
    refine ⟨θ,fun x => ?_⟩
    have h : (∑ q : Bits 0, θ q * walsh q x) = θ x * walsh x x := by
      rw [Finset.sum_eq_single x]
      · intro q hq hne; exact False.elim (hne (Subsingleton.elim _ _))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h]
    simp [walsh]
  | succ n ih =>
    let plus : Bits n → ℝ := fun u => (θ (Fin.cons false u) + θ (Fin.cons true u))/2
    let minus : Bits n → ℝ := fun u => (θ (Fin.cons false u) - θ (Fin.cons true u))/2
    obtain ⟨p,hp⟩ := ih plus
    obtain ⟨m,hm⟩ := ih minus
    let c : Bits (n+1) → ℝ := fun q => if q 0 then m (Fin.tail q) else p (Fin.tail q)
    refine ⟨c,fun x => ?_⟩
    rw [← Fin.cons_self_tail x]
    have e : (∑ q : Bits (n+1), c q * walsh q (Fin.cons (x 0) (Fin.tail x))) =
      ∑ z : Bits n × Bool, c (Fin.cons z.2 z.1) * walsh (Fin.cons z.2 z.1) (Fin.cons (x 0) (Fin.tail x)) := by
        apply Fintype.sum_equiv (StateFactor.splitBits n)
        intro q
        simp [StateFactor.splitBits]
    rw [e,Fintype.sum_prod_type]
    cases ex : x 0
    · simp only [Fintype.sum_bool, walsh_cons,c,Fin.cons_zero,Fin.tail_cons, Bool.false_eq_true,ite_false,ite_true, Bool.false_and, Bool.true_and, ex]
      simp only [bitSign, Bool.false_eq_true, ite_false, one_mul]
      rw [Finset.sum_add_distrib,← hp,← hm]
      dsimp [plus,minus]
      ring
    · simp only [Fintype.sum_bool, walsh_cons,c,Fin.cons_zero,Fin.tail_cons, Bool.false_eq_true,ite_false,ite_true, Bool.false_and, Bool.true_and, ex]
      simp only [bitSign, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
      simp_rw [mul_neg]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,← hp,← hm]
      dsimp [plus,minus]
      ring

#print axioms walsh_expansion
end
end NoAncilla
