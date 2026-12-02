module

public import NegativeScalar

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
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
set_option maxHeartbeats 2000000

theorem harmonic_Ico (k:ℕ):∑j∈Ico 1 (k+1),1/(j:ℝ)=harmonic k:=by
  rw [harmonic_range,sum_Ico_eq_sum_range]
  rw [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j hj
  push_cast
  ring

theorem shifted_harmonic_lower (k:ℕ)(e:ℝ)(he:0≤ e):
    harmonic k-2*e≤∑j∈Ico 1 (k+1),1/((j:ℝ)+e):=by
  have hs:(∑j∈Ico 1 (k+1),(1/(j:ℝ)-e/(j:ℝ)^2))≤
      ∑j∈Ico 1 (k+1),1/((j:ℝ)+e):=sum_le_sum (fun j hj=>reciprocal_lower _ _ (by
        have h:0< j:=(mem_Ico.mp hj).1
        positivity) he)
  rw [sum_sub_distrib,harmonic_Ico] at hs
  have hE:(∑j∈Ico 1 (k+1),e/(j:ℝ)^2)=e*∑j∈Ico 1 (k+1),1/(j:ℝ)^2:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hE] at hs
  have hB:=mul_le_mul_of_nonneg_left (reciprocal_sq_sum_le k) he
  linarith

theorem negTail_reindex (n:ℕ):
    negTailSum n=∑j∈Ico 1 (n-2),negTerm n (j+1):=by
  unfold negTailSum
  apply sum_bij (fun d _=>d-1)
  · intro d hd
    obtain ⟨h1,h2⟩:=mem_Ico.mp hd
    exact mem_Ico.mpr (by omega)
  · intro a ha b hb h
    have ha':2≤ a:=(mem_Ico.mp ha).1
    have hb':2≤ b:=(mem_Ico.mp hb).1
    omega
  · intro j hj
    obtain ⟨h1,h2⟩:=mem_Ico.mp hj
    exact ⟨j+1,mem_Ico.mpr (by omega),by omega⟩
  · intro d hd
    rw [show d-1+1=d by have :=(mem_Ico.mp hd).1;omega]

theorem negTerm_lower {n j:ℕ}(hn:4≤ n)(hj:1≤ j)(hjn:j< n-2):
    ((n:ℝ)-3)/((j:ℝ)+negEPS n)-1≤ negTerm n (j+1):=by
  have hE:0< negEPS n:=neg_eps_pos (by omega)
  have hB:0<(n:ℝ)-(j:ℝ)-1:=by
    have hjR:(j:ℝ)+2< n:=by exact_mod_cast (show j+2< n by omega)
    linarith
  have hJ:0<(j:ℝ)+negEPS n:=by positivity
  have hcast1:((n-(j+1)-1:ℕ):ℝ)=(n:ℝ)-(j:ℝ)-2:=by
    rw [Nat.cast_sub (by omega :1≤ n-(j+1)),Nat.cast_sub (by omega :j+1≤ n),Nat.cast_add,Nat.cast_one]
    ring
  have hcast2:((n-(j+1):ℕ):ℝ)=(n:ℝ)-(j:ℝ)-1:=by
    rw [Nat.cast_sub (by omega :j+1≤ n),Nat.cast_add,Nat.cast_one]
    ring
  unfold negTerm negLambda
  rw [hcast1,hcast2,Nat.cast_add,Nat.cast_one]
  have he:((j:ℝ)+1-(1-negEPS n))=(j:ℝ)+negEPS n:=by ring
  rw [he]
  have hEq:(((n:ℝ)-(j:ℝ)-2)^2)/(((j:ℝ)+negEPS n)*((n:ℝ)-(j:ℝ)-1)) =
      (((n:ℝ)-(j:ℝ)-3)+1/((n:ℝ)-(j:ℝ)-1))/((j:ℝ)+negEPS n):=by
    field_simp
    ring
  rw [hEq]
  have heq:((n:ℝ)-3)/((j:ℝ)+negEPS n)-1=
      ((n:ℝ)-3-((j:ℝ)+negEPS n))/((j:ℝ)+negEPS n):=by field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ hJ.le
  linarith [show 0≤ 1/((n:ℝ)-(j:ℝ)-1) by positivity]

theorem negTail_lower {n:ℕ}(hn:4≤ n):
    ((n:ℝ)-3)*(harmonic (n-3)-1-2*negEPS n)≤ negTailSum n:=by
  rw [negTail_reindex]
  have hS:(∑j∈Ico 1 (n-2),(((n:ℝ)-3)/((j:ℝ)+negEPS n)-1))≤
      ∑j∈Ico 1 (n-2),negTerm n (j+1):=by
    -- ensure the subtraction is inside the sum
    apply sum_le_sum
    intro j hj
    exact negTerm_lower hn (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  have hT:(∑j∈Ico 1 (n-2),(((n:ℝ)-3)/((j:ℝ)+negEPS n)-1))=
      ((n:ℝ)-3)*(∑j∈Ico 1 (n-2),1/((j:ℝ)+negEPS n))-((n:ℝ)-3):=by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one,mul_sum]
    have he:((n-2-1:ℕ):ℝ)=(n:ℝ)-3:=by rw [Nat.cast_sub (by omega :1≤ n-2),Nat.cast_sub (by omega :2≤ n),Nat.cast_ofNat,Nat.cast_one];ring
    rw [he]
    congr 1
    apply sum_congr rfl
    intro j hj
    ring
  rw [hT] at hS
  have hH:=shifted_harmonic_lower (n-3) (negEPS n) (neg_eps_pos (by omega :2≤ n)).le
  rw [show n-3+1=n-2 by omega] at hH
  have hnR:(4:ℝ)≤ n:=by exact_mod_cast hn
  have hmul:=mul_le_mul_of_nonneg_left hH (show 0≤(n:ℝ)-3 by linarith)
  nlinarith only [hS,hmul]

theorem negTail_nonneg {n:ℕ}:0≤ negTailSum n:=by
  unfold negTailSum negTerm
  apply sum_nonneg
  intro d hd
  have h1:2≤ d:=(mem_Ico.mp hd).1
  have hn:2≤ n:=by have :=(mem_Ico.mp hd).2;omega
  have hnR:(2:ℝ)≤ d:=by exact_mod_cast h1
  have hdl:0≤(d:ℝ)-negLambda n:=by unfold negLambda;linarith [neg_eps_pos hn]
  positivity

end
end Pancake
