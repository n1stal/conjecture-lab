module
public import VeroneseOdd
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

def nonnegative (f:Series):Prop := ∀n,0≤coeff n f

theorem dominates_nonnegative {f g:Series}(h:dominates f g):nonnegative f :=
  fun n=>(abs_nonneg _).trans (h n)

theorem self_dom {f:Series}(h:nonnegative f):dominates f f := by
  intro n
  rw [abs_of_nonneg (h n)]

theorem dominates_trans {f g h:Series}(h1:dominates f g)(h2:dominates g h):dominates f h := by
  intro n
  have hg:0≤coeff n g:=dominates_nonnegative h2 n
  have H:=h1 n
  rw [abs_of_nonneg hg] at H
  exact (h2 n).trans H

theorem onePlus_nonneg : nonnegative (1+(X:Series)) := by
  intro n
  rw [map_add,coeff_one,coeff_X]
  split_ifs <;> decide

theorem onePlus_self : dominates (1+(X:Series)) (1+X):=self_dom onePlus_nonneg

theorem onePlusSquare_dom :
    dominates ((1+(X:Series))^2) (1+X^2) := by
  intro n
  rw [show (1+(X:Series))^2=1+2*X+X^2 by ring]
  simp only [map_add,coeff_one,coeff_X_pow]
  have he : coeff n ((2:Series)*X)=(2:ℤ)*coeff n (X:Series) := by
    rw [show (2:Series)=C (2:ℤ) by simp,coeff_C_mul]
  rw [he,coeff_X]
  split_ifs <;> decide

def HNum (p:ℕ)(g:Series):Series := (1-X^2)^p*g

theorem HNum_from_invol (p q:ℕ)(g:Series)(h:q≤p):
    HNum p g=(1+X)^(p-q)*involNum p q g := by
  unfold HNum involNum
  rw [show (1-(X:Series)^2)=(1-X)*(1+X) by ring,mul_pow]
  have he:(p-q)+q=p:=by omega
  calc
    _ = (1-X)^p*(1+X)^((p-q)+q)*g := by rw [he]
    _ = _ := by rw [pow_add];ring

theorem invol_from_HNum (p q:ℕ)(g:Series)(h:p≤q):
    involNum p q g=(1+X)^(q-p)*HNum p g := by
  unfold HNum involNum
  rw [show (1-(X:Series)^2)=(1-X)*(1+X) by ring,mul_pow]
  have he:(q-p)+p=q:=by omega
  calc
    _ = (1-X)^p*(1+X)^((q-p)+p)*g := by rw [he]
    _ = _ := by rw [pow_add];ring

theorem dim_select_two (p q:ℕ)(f:Series):
    dimNum p q (select 2 f)=select 2 ((1+X)^(p+q)*dimNum p q f) := by
  rw [dim_select 2 p q (by decide),show geo 2 (X:Series)=1+X by simp [geo,Finset.sum_range_succ],mul_comm]

theorem invol_select_two (p q:ℕ)(g:Series):
    involNum p q (select 2 g)=select 2 ((1+X^2)^q*HNum p g) := by
  unfold involNum HNum
  rw [select_plus 2 (by decide),select_minus 2 (by decide)]
  ring

theorem square_pow_dom (q:ℕ):
    dominates ((1+(X:Series))^(2*q)) ((1+X^2)^q) := by
  rw [pow_mul]
  exact dominates_pow _ _ onePlusSquare_dom q

/-- Doubling preserves effectivity under the standard nonnegative numerator
property of the fixed rational polytope. For p≥q even that premise is unnecessary. -/
theorem double_veronese_effective (p q:ℕ)(f g:Series)
    (h:dominates (dimNum p q f) (involNum p q g))
    (hH:p≥q ∨ nonnegative (HNum p g)) :
    dominates (dimNum p q (select 2 f)) (involNum p q (select 2 g)) := by
  rw [dim_select_two,invol_select_two]
  apply select_dom
  by_cases hp:q≤p
  · have hh:=dominates_mul _ _ _ _ (dominates_pow _ _ onePlus_self (p-q)) h
    rw [←HNum_from_invol _ _ _ hp] at hh
    have H:=dominates_mul _ _ _ _ (square_pow_dom q) hh
    have he:2*q+(p-q)=p+q:=by omega
    rw [←mul_assoc,←pow_add,he] at H
    exact H
  · have hN:nonnegative (HNum p g):=by rcases hH with hH|hH;exact (hp hH).elim;exact hH
    have H1:=dominates_mul _ _ _ _ (dominates_pow _ _ onePlus_self (p+q)) h
    rw [invol_from_HNum _ _ _ (by omega),←mul_assoc,←pow_add,show p+q+(q-p)=2*q by omega] at H1
    apply dominates_trans H1
    exact dominates_mul _ _ _ _ (square_pow_dom q) (self_dom hN)

#print axioms double_veronese_effective
end
end ClarkeDilates
