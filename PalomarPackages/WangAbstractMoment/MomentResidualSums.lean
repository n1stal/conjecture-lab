module
public import MomentSortedResidual
public import MomentGroupedConditions

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem residual_sum_grouped (v:I→ℝ)(i0:I)(k:ℕ)(R:ResidualData v i0 k)
    (_ha:0<v i0)(F:ℝ→ℝ)(hF:F 0=0):
    ∑i,F (v i) = F (v i0)+∑j:Fin k,(multiplicity v R.y j:ℝ)*F (R.r j):=by
  classical
  have he(i:I):F (v i)=
      (if i=i0 then F (v i0) else 0)+
      ∑ j:Fin k,if (v i)^2=R.y j then F (R.r j) else 0:=by
    by_cases h:i=i0
    · subst i
      rw [ite_eq_left rfl]
      have hz:(∑ j:Fin k,if (v i0)^2=R.y j then F (R.r j) else 0)=0:=by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ite_eq_right (Ne.symm (R.hytop j j.isLt).ne)]
      rw [hz,add_zero]
    · rw [ite_eq_right h,zero_add]
      rcases R.hcls i h with h0|⟨j,hj,hv⟩
      · rw [h0,hF]
        symm
        apply Finset.sum_eq_zero
        intro l hl
        rw [ite_eq_right]
        norm_num
        exact (R.hy0 l l.isLt).ne
      · let l:Fin k:=⟨j,hj⟩
        rw [Finset.sum_eq_single l]
        · rw [ite_eq_left hv,R.hrep j hj i hv]
        · intro t ht htl
          apply ite_eq_right
          intro h
          exact htl (residual_injective v i0 k R (h.symm.trans hv))
        · simp
  rw [Finset.sum_congr rfl (fun i _=>he i)]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  have ht:(∑i,if i=i0 then F (v i0) else 0)=F (v i0):=by simp
  rw [ht]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,multiplicity]

theorem residual_moments (v:I→ℝ)(i0:I)(k:ℕ)(R:ResidualData v i0 k)
    (ha:0<v i0)(hm:∀j,1≤j→j≤k→∑i,(v i)^(2*j+1)=0):
    ∀j<k,(v i0)^3*((v i0)^2)^j+
      ∑ i:Fin k,(multiplicity v R.y i:ℝ)*(R.r i)^3*(R.y i)^j=0:=by
  intro j hj
  have H:=residual_sum_grouped v i0 k R ha (fun z=>z^(2*(j+1)+1)) (by simp)
  rw [hm (j+1) (by omega) (by omega)] at H
  have hpow(z:ℝ):z^(2*(j+1)+1)=z^3*(z^2)^j:=by
    rw[show 2*(j+1)+1=3+2*j by omega,pow_add,pow_mul]
  simp_rw [hpow] at H
  rw [show (∑ i:Fin k,(multiplicity v R.y i:ℝ)*((R.r i)^3*((R.r i)^2)^j))=
      ∑ i:Fin k,(multiplicity v R.y i:ℝ)*(R.r i)^3*(R.y i)^j by
    apply Finset.sum_congr rfl
    intro i hi
    rw [R.hrsq i i.isLt]
    ring] at H
  exact H.symm

theorem residual_mass (v:I→ℝ)(i0:I)(k:ℕ)(R:ResidualData v i0 k)(ha:0<v i0):
    (∑i,(v i)^2)=(v i0)^2+∑j:Fin k,(multiplicity v R.y j:ℝ)*R.y j:=by
  have H:=residual_sum_grouped v i0 k R ha (fun z=>z^2) (by simp)
  rw [H]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [R.hrsq j j.isLt]

noncomputable def nonzeroCount (v:I→ℝ):ℕ := by
  classical
  exact (univ.filter fun i=>v i≠0).card

theorem residual_count (v:I→ℝ)(i0:I)(k:ℕ)(R:ResidualData v i0 k)(ha:0<v i0):
    (nonzeroCount v:ℝ)=1+∑j:Fin k,(multiplicity v R.y j:ℝ):=by
  classical
  have H:=residual_sum_grouped v i0 k R ha (fun z=>if z=0 then 0 else 1) (by simp)
  have hL:(∑i,if v i=0 then (0:ℝ) else 1)=(nonzeroCount v:ℝ):=by
    simp_rw [show ∀i:I,(if v i=0 then (0:ℝ) else 1)=(if v i≠0 then 1 else 0) by intro i;by_cases hh:v i=0 <;> simp[hh]]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,nonzeroCount]
  rw [hL,ite_eq_right ha.ne'] at H
  have hR(j:Fin k): (R.r j)≠0:=by intro hz;have hh:=R.hrsq j j.isLt;rw[hz] at hh; nlinarith [R.hy0 j j.isLt]
  simp only [hR,ite_false,mul_one] at H
  exact H

omit [DecidableEq I] in
theorem signedTail_abs_le_count (v:I→ℝ)(t:ℝ):
    |signedTail v t|≤(nonzeroCount v:ℝ):=by
  classical
  unfold signedTail
  calc
    _≤∑i,|(Set.Ioc 0 |v i|).indicator (fun _=>tailSign (v i)) t|:=abs_sum_le_sum_abs _ _
    _≤∑i,if v i≠0 then (1:ℝ) else 0:=by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h:v i=0
      · rw [h,abs_zero]
        have hn:t∉Set.Ioc (0:ℝ) 0:=by simp
        simp
      · rw [ite_eq_left h]
        by_cases ht:t∈Set.Ioc 0 |v i|
        · rw [Set.indicator_of_mem ht]
          unfold tailSign
          split <;> norm_num
        · simp[Set.indicator_of_notMem ht]
    _=(nonzeroCount v:ℝ):=by rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,nonzeroCount]

#print axioms residual_moments
#print axioms residual_count
#print axioms signedTail_abs_le_count
end WangMomentSharp
