module
public import RadixCode
public import ScalarRoot
public import ActualAmplification

@[expose] public section
namespace C19
noncomputable section
open Finset Complex Matrix
open scoped BigOperators ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000

def powerTotal (s : Finset ℕ) (q : ℝ) : ℝ := ∑ e ∈ s, q^e
def localTotal (q : ℝ) (t : PIdx→ℕ) : ℝ := ∑ j : PIdx, q^(t j)
def powerProb (q : ℝ) (t : PIdx→ℕ) (j : PIdx) : ℝ := q^(t j)/localTotal q t

theorem localTotal_pos (q : ℝ) (t : PIdx→ℕ) (hq : 0<q) : 0<localTotal q t := by
  unfold localTotal
  exact Finset.sum_pos (fun j _ => pow_pos hq _) Finset.univ_nonempty

theorem powerProb_full (q : ℝ) (t : PIdx→ℕ) (hq : 0<q) : FullProb4 (powerProb q t) := by
  have hp (j : PIdx) : 0<powerProb q t j := div_pos (pow_pos hq _) (localTotal_pos q t hq)
  refine ⟨⟨fun j => (hp j).le,?_⟩,hp⟩
  unfold powerProb
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,← localTotal, mul_inv_cancel₀ (localTotal_pos q t hq).ne']

def fullLocals (h c : ℕ) (q : ℝ) : Fin (h+1)→PIdx→ℝ :=
  fun i => powerProb q (localExponents h c i)

theorem fullLocals_full (h c : ℕ) (q : ℝ) (hq : 0<q) (i : Fin (h+1)) :
    FullProb4 (fullLocals h c q i) := powerProb_full q _ hq

theorem fullLocals_common (h c d : ℕ) (q : ℝ) (i : Fin h) :
    fullLocals h c q i.succ=fullLocals h d q i.succ := by
  simp [fullLocals,localExponents]

theorem gapTotal_eq (h c : ℕ) (hc : c≤4) (q : ℝ) :
    (∏ i : Fin (h+1), localTotal q (localExponents h c i)) =
      powerTotal (gapSet (4*4^h) (c*4^h)) q := by
  unfold localTotal powerTotal
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, localExponents_sum]
  calc
    _ = ∑ e : ↥(gapSet (4*4^h) (c*4^h)), q^e.val :=
      Fintype.sum_equiv (gapEquiv h c hc)
        (fun a : Hidden (h+1) => q^(gapExponent h c a))
        (fun e : ↥(gapSet (4*4^h) (c*4^h)) => q^e.val)
        (by intro a; rfl)
    _ = _ := by
      exact Finset.sum_attach _ _

theorem fullLocals_jointProb (h c : ℕ) (hc : c≤4) (q : ℝ) (a : Hidden (h+1)) :
    jointProb (fullLocals h c q) a =
      q^(gapExponent h c a)/powerTotal (gapSet (4*4^h) (c*4^h)) q := by
  unfold jointProb fullLocals powerProb
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,localExponents_sum,gapTotal_eq h c hc]

theorem localPurity_split (h : ℕ) (q : ℝ) (c : ℕ) :
    (∑ a, jointProb (fullLocals h c q) a ^ 2) =
      (∑ j, powerProb q (lastExponent (4^h) c) j ^2) *
        ∏ i : Fin h, ∑ j, powerProb q (commonExponents h i) j ^2 := by
  rw [jointProb_purity_product,Fin.prod_univ_succ]
  simp [fullLocals,localExponents]

theorem sum_powerProb_sq (q : ℝ) (t : PIdx→ℕ) :
    (∑ j, powerProb q t j ^2)=
      (∑ j, (q^(t j))^2)/(localTotal q t)^2 := by
  simp only [powerProb,div_pow,div_eq_mul_inv,mul_pow,inv_pow]
  rw [← Finset.sum_mul]

theorem last_purity_two (L : ℕ) (q : ℝ) :
    (∑ j, powerProb q (lastExponent L 2) j ^2) =
      oneVarPurity (fullA q (q^L)) (fullB q (q^L)) (q*(q^L)^2) := by
  rw [sum_powerProb_sq]
  unfold oneVarPurity fullA fullB
  congr 1
  · norm_num [Fin.sum_univ_succ,lastExponent,Fin.isValue,pow_add,pow_mul]
    ring
  · congr 1
    norm_num [localTotal,Fin.sum_univ_succ,lastExponent,Fin.isValue,pow_add,pow_mul]
    ring

theorem last_purity_three (L : ℕ) (q : ℝ) :
    (∑ j, powerProb q (lastExponent L 3) j ^2) =
      oneVarPurity (fullA q (q^L)) (fullB q (q^L)) ((q^L)^2) := by
  rw [sum_powerProb_sq]
  unfold oneVarPurity fullA fullB
  congr 1
  · norm_num [Fin.sum_univ_succ,lastExponent,Fin.isValue,pow_add,pow_mul]
    ring
  · congr 1
    norm_num [localTotal,Fin.sum_univ_succ,lastExponent,Fin.isValue,pow_add,pow_mul]
    ring

theorem fullLocals_purity_strict (h : ℕ) (q : ℝ) (hq : 1<q)
    (hroot : q*(q^(4^h:ℕ))^5=1+q^(4^h:ℕ)+(q^(4^h:ℕ))^2) :
    (jointChoi (fullLocals h 2 q)*jointChoi (fullLocals h 2 q)).trace.re <
    (jointChoi (fullLocals h 3 q)*jointChoi (fullLocals h 3 q)).trace.re := by
  rw [jointChoi_purity,jointChoi_purity,localPurity_split,localPurity_split,
      last_purity_two,last_purity_three]
  apply mul_lt_mul_of_pos_right (full_last_purity q _ hq (pow_pos (by linarith) _) hroot)
  apply Finset.prod_pos
  intro i _
  apply Finset.sum_pos
  · intro j _
    exact pow_pos ((powerProb_full q _ (by linarith)).2 j) _
  · exact Finset.univ_nonempty

#print axioms fullLocals_jointProb
#print axioms fullLocals_purity_strict
end
end C19
