module
public import VeroneseCore
public import Mathlib.Algebra.Ring.Parity
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

def geo (m:ℕ)(x:Series):Series := ∑ i∈Finset.range m,x^i

theorem geo_mul (m:ℕ)(x:Series):(1-x)*geo m x=1-x^m := by
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    rw [geo,Finset.sum_range_succ,←geo,mul_add,ih,pow_succ]
    ring

theorem coeff_geo_pos (m n:ℕ):
    coeff n (geo m X)=if n<m then 1 else 0 := by
  unfold geo
  simp only [map_sum,coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_negX_pow (i n:ℕ):
    coeff n ((-X:Series)^i)=if n=i then (-1:ℤ)^i else 0 := by
  have H : (-X:Series)^i=C ((-1:ℤ)^i)*X^i := by
    rw [map_pow,map_neg,map_one,←mul_pow]
    simp
  rw [H,coeff_C_mul,coeff_X_pow]
  split_ifs <;> simp

theorem coeff_geo_neg (m n:ℕ):
    coeff n (geo m (-X))=if n<m then (-1:ℤ)^n else 0 := by
  unfold geo
  simp only [map_sum,coeff_negX_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem geo_dom (m:ℕ):dominates (geo m X) (geo m (-X)) := by
  intro n
  rw [coeff_geo_pos,coeff_geo_neg]
  split_ifs <;> simp [abs_pow]

theorem geo_self (m:ℕ):dominates (geo m X) (geo m X) := by
  intro n
  rw [coeff_geo_pos]
  split_ifs <;> simp

def dimNum (p q:ℕ)(f:Series):Series := (1-X)^(p+q)*f
def involNum (p q:ℕ)(f:Series):Series := (1-X)^p*(1+X)^q*f

theorem dim_select (m p q:ℕ)(hm:0<m)(f:Series):
    dimNum p q (select m f)=select m (dimNum p q f*(geo m X)^(p+q)) := by
  unfold dimNum
  rw [show (1-X)^(p+q)*f*(geo m X)^(p+q)=
    (((1-X)*geo m X)^(p+q))*f by rw [mul_pow];ring,
    geo_mul,select_minus m hm]

theorem invol_select (m p q:ℕ)(hm:0<m)(ho:Odd m)(f:Series):
    involNum p q (select m f)=
      select m (involNum p q f*((geo m X)^p*(geo m (-X))^q)) := by
  unfold involNum
  have hg : (1+X)*geo m (-X)=1+(X:Series)^m := by
    have H:=geo_mul m (-X:Series)
    rw [ho.neg_pow] at H
    simpa only [sub_neg_eq_add] using H
  rw [show (1-X)^p*(1+X)^q*f*((geo m X)^p*(geo m (-X))^q)=
    (((1-X)*geo m X)^p)*(((1+X)*geo m (-X))^q)*f by
      rw [mul_pow,mul_pow];ring,geo_mul,hg]
  simp only [mul_assoc,select_minus m hm,select_plus m hm]

/-- General odd Veronese preservation, for arbitrary count series, with no
geometric or positivity assumption beyond effectivity of the initial numerator. -/
theorem odd_veronese_effective (p q m:ℕ)(hm:0<m)(ho:Odd m)(f g:Series)
    (h:dominates (dimNum p q f) (involNum p q g)) :
    dominates (dimNum p q (select m f)) (involNum p q (select m g)) := by
  rw [dim_select m p q hm,invol_select m p q hm ho]
  apply select_dom
  apply dominates_mul _ _ _ _ h
  rw [pow_add]
  exact dominates_mul _ _ _ _ (dominates_pow _ _ (geo_self m) p)
    (dominates_pow _ _ (geo_dom m) q)

#print axioms odd_veronese_effective
end
end ClarkeDilates
