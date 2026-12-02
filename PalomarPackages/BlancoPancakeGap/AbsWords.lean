module

public import PancakeAbsModel

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
variable {n:ℕ}

/-- A word indexed by positions rather than labels. -/
def absWord (r:Fin n→ZMod 5) (p:Perm n):List (Fin 5) :=
  List.ofFn fun i:Fin n => ⟨(r (p.symm i)).val, ZMod.val_lt _⟩

def flipWord (k:ℕ) (w:List (Fin 5)):List (Fin 5) :=
  (w.take k).reverse ++ w.drop k

def prefixCharge (k:ℕ) (w:List (Fin 5)):ℕ :=
  ((w.take k).map Fin.val).sum % 5

def upWeight (c:ℕ):ℕ :=
  if c=0 then 100000000 else if c=1 ∨ c=4 then 30901700 else 80901700

/-- Positive supersolution theorem for an arbitrary collection of involutions. -/
theorem ground_state {I K:Type*} [Fintype I] [Fintype K]
    (T:K→I→I) (inv:∀k,Function.Involutive (T k))
    (c:I→K→ℝ) (hc:∀i k,0≤c i k)
    (hs:∀i k,c (T k i) k=c i k)
    (V:I→ℝ) (hV:∀i,0<V i) (t:ℝ)
    (hv:∀i,∑ k,c i k*V (T k i) ≤ ((Fintype.card K:ℝ)-t)*V i)
    (u:I→ℝ):
    t*(∑ i,(u i)^2) ≤ ∑ i,∑ k,((u i)^2-c i k*u i*u (T k i)) := by
  classical
  have hpoint (i:I)(k:K) : c i k*u i*u (T k i) ≤
      (c i k*((u i)^2*V (T k i)/V i + (u (T k i))^2*V i/V (T k i)))/2 := by
    have hvv : 0<V i*V (T k i):=mul_pos (hV i) (hV _)
    have he : ( (u i)^2*V (T k i)/V i + (u (T k i))^2*V i/V (T k i))*(V i*V (T k i)) =
        (u i*V (T k i))^2+(u (T k i)*V i)^2 := by
      field_simp [ne_of_gt (hV i),ne_of_gt (hV (T k i))]
    have hineq : 2*u i*u (T k i) ≤
        (u i)^2*V (T k i)/V i + (u (T k i))^2*V i/V (T k i) := by
      apply le_of_mul_le_mul_right _ hvv
      rw [he]
      nlinarith [sq_nonneg (u i*V (T k i)-u (T k i)*V i)]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hineq (hc i k)]
  have hsums : (∑ i,∑ k,c i k*u i*u (T k i)) ≤
      ∑ i,∑ k,c i k*((u i)^2*V (T k i)/V i) := by
    calc
      _ ≤ ∑ i,∑ k,(c i k*((u i)^2*V (T k i)/V i+(u (T k i))^2*V i/V (T k i)))/2 :=
        sum_le_sum (fun i _=>sum_le_sum (fun k _=>hpoint i k))
      _ = _ := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro k _
        simp_rw [mul_add,add_div,sum_add_distrib,←sum_div]
        have he : (∑ i,c i k*((u (T k i))^2*V i/V (T k i))) =
            ∑ i,c i k*((u i)^2*V (T k i)/V i) := by
          let e:Equiv.Perm I := (inv k).toPerm (T k)
          calc
            _ = ∑ i,c (e i) k*((u (e i))^2*V (T k (e i))/V (e i)) := by
              apply sum_congr rfl
              intro i _
              change c i k * _ = c (T k i) k * ((u (T k i))^2*V (T k (T k i))/V (T k i))
              rw [hs,inv k i]
            _ = _ := Equiv.sum_comp e (fun i=>c i k*((u i)^2*V (T k i)/V i))
        rw [he]
        ring
  have hrow : (∑ i,∑ k,c i k*((u i)^2*V (T k i)/V i)) ≤
      ((Fintype.card K:ℝ)-t)*(∑ i,(u i)^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ = ((u i)^2/V i)*(∑ k,c i k*V (T k i)) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ ((u i)^2/V i)*(((Fintype.card K:ℝ)-t)*V i) := mul_le_mul_of_nonneg_left (hv i) (div_nonneg (sq_nonneg _) (hV i).le)
      _ = _ := by field_simp [ne_of_gt (hV i)]
  rw [show (∑ i,∑ k,((u i)^2-c i k*u i*u (T k i))) =
      (Fintype.card K:ℝ)*(∑ i,(u i)^2)-(∑ i,∑ k,c i k*u i*u (T k i)) by
    simp_rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]]
  linarith
end
end Pancake
