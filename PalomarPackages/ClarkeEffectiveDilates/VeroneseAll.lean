module
public import VeroneseEven
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

theorem select_comp (m n:ℕ)(f:Series):
    select m (select n f)=select (n*m) f := by
  ext r
  simp [select_coeff,mul_assoc]

theorem geo_sq_nonneg (m:ℕ):nonnegative (geo m ((X:Series)^2)) := by
  intro n
  unfold geo
  simp only [map_sum,←pow_mul,coeff_X_pow]
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> decide

theorem select_Xsq (m:ℕ)(hm:0<m)(f:Series):
    select m (((X:Series)^2)^m*f)=X^2*select m f := by
  rw [←pow_mul,Nat.mul_comm 2 m,pow_mul,pow_two,mul_assoc,select_X m hm,select_X m hm,pow_two,mul_assoc]

theorem select_minus_sq (m:ℕ)(hm:0<m)(p:ℕ)(f:Series):
    select m ((1-((X:Series)^2)^m)^p*f)=(1-X^2)^p*select m f := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ' (1-((X:Series)^2)^m) p,mul_assoc,sub_mul,one_mul,select_sub,select_Xsq m hm,ih]
    rw [pow_succ' (1-(X:Series)^2) p]
    ring

theorem HNum_select (m p:ℕ)(hm:0<m)(g:Series):
    HNum p (select m g)=select m (HNum p g*(geo m (X^2))^p) := by
  unfold HNum
  rw [show (1-X^2)^p*g*(geo m (X^2))^p=(((1-X^2)*geo m (X^2))^p)*g by
    rw [mul_pow];ring,geo_mul,select_minus_sq m hm]

theorem HNum_nonnegative_select (m p:ℕ)(hm:0<m)(g:Series)
    (h:nonnegative (HNum p g)):nonnegative (HNum p (select m g)) := by
  rw [HNum_select m p hm]
  exact dominates_nonnegative (select_dom m _ _
    (dominates_mul _ _ _ _ (self_dom h) (dominates_pow _ _ (self_dom (geo_sq_nonneg m)) p)))

/-- Full Veronese preservation in the actual source setting: the only
auxiliary hypothesis outside effectivity is the known ordinary rational
Ehrhart numerator positivity if p<q. -/
theorem all_veronese_effective (p q m:ℕ)(hm:0<m)(f g:Series)
    (h:dominates (dimNum p q f) (involNum p q g))
    (hH:p≥q ∨ nonnegative (HNum p g)) :
    dominates (dimNum p q (select m f)) (involNum p q (select m g)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases ho:Odd m
    · exact odd_veronese_effective p q m hm ho f g h
    · have hm2 : m=2*(m/2) := by have hE:Even m:=Nat.not_odd_iff_even.mp ho; obtain ⟨k,hk⟩:=hE; omega
      have hpos:0<m/2:=by omega
      have hlt:m/2<m:=by omega
      have hh:=ih (m/2) hlt hpos
      have h2:=double_veronese_effective p q (select (m/2) f) (select (m/2) g) hh
        (hH.imp id (HNum_nonnegative_select (m/2) p hpos g))
      rw [select_comp,select_comp,Nat.mul_comm (m/2) 2,←hm2] at h2
      exact h2

#print axioms all_veronese_effective
end
end ClarkeDilates
