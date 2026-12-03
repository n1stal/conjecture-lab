import RecoveredMaskPermutation
import Mathlib.Order.Interval.Finset.Fin
noncomputable section
open scoped BigOperators
open Equiv Finset
namespace FranklRecovery.Rank
set_option linter.unusedSimpArgs false
attribute [local instance] Classical.propDecidable

def precomp {α:Type*} (σ:Equiv.Perm α):Equiv.Perm (Equiv.Perm α) where
  toFun e:=σ.trans e
  invFun e:=σ.symm.trans e
  left_inv e:=by ext x;simp
  right_inv e:=by ext x;simp

theorem maskAt_swap {n:ℕ}(j a:Fin n)(hj:j≤a)(e:Equiv.Perm (Fin n)) :
    maskAt n j ((Equiv.swap j a).trans e)=maskAt n j e:=by
  funext i
  let u:=e.symm i
  have h : ((Equiv.swap j a) u).val < j.val ↔ u.val<j.val:=by
    by_cases h1:u=j
    · subst j
      simp only [Equiv.swap_apply_left,lt_self_iff_false,iff_false]
      exact Nat.not_lt.mpr hj
    by_cases h2:u=a
    · subst a
      simp only [Equiv.swap_apply_right,lt_self_iff_false,false_iff]
      exact Nat.not_lt.mpr hj
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  change (if ((Equiv.swap j a) u).val< j.val then false else true)=
    (if u.val<j.val then false else true)
  simp only [h]

/-- Any later coordinate is equally frequent as the very next coordinate,
even after allowing an arbitrary functional of the selected mask as weight. -/
theorem swap_next_rank {n:ℕ}(j a:Fin n)(hj:j≤a)
    (φ:(Fin n→Bool)→Fin n→ℝ) :
    (∑ e:Equiv.Perm (Fin n),φ (maskAt n j e) (e a)) =
    ∑ e:Equiv.Perm (Fin n),φ (maskAt n j e) (e j):=by
  let f:Equiv.Perm (Fin n)→ℝ:=fun e=>φ (maskAt n j e) (e j)
  calc
    _=∑ e,f ((precomp (Equiv.swap j a)) e):=by
      apply Finset.sum_congr rfl
      intro e _
      change _=φ (maskAt n j ((Equiv.swap j a).trans e)) (e ((Equiv.swap j a) j))
      rw [maskAt_swap j a hj e, Equiv.swap_apply_left]
    _=_:=Equiv.sum_comp (precomp (Equiv.swap j a)) f

/-- The fresh coordinate at the first unheld order position, with an arbitrary
real native moment (no sign, entropy, or boundedness assumptions). -/
def freshSum (n k:ℕ)(e:Equiv.Perm (Fin n))(φ:(Fin n→Bool)→Fin n→ℝ):ℝ:=
  ∑ i:Fin n, if maskAt n k e i = true then φ (maskAt n k e) i else 0

theorem fresh_reindex {n:ℕ}(j:Fin n)(e:Equiv.Perm (Fin n))
    (φ:(Fin n→Bool)→Fin n→ℝ) :
    freshSum n j e φ =∑ a ∈ Ici j,φ (maskAt n j e) (e a):=by
  unfold freshSum
  rw [←Equiv.sum_comp e (fun i:Fin n=>if maskAt n j e i=true then φ (maskAt n j e) i else 0)]
  have h : ∀a:Fin n,(if maskAt n j e (e a)=true then φ (maskAt n j e) (e a) else 0) =
      (if j≤a then φ (maskAt n j e) (e a) else 0):=by
    intro a
    by_cases h:j≤a
    · simp [maskAt,h,show ¬a.val<j.val from Nat.not_lt.mpr h]
    · simp [maskAt,h,show a.val<j.val from Nat.lt_of_not_ge h]
  simp only [h]
  rw [←Finset.sum_filter]
  congr 1
  ext a
  simp

theorem genuine_rank_next {n:ℕ}(j:Fin n)(φ:(Fin n→Bool)→Fin n→ℝ) :
    (∑e:Equiv.Perm (Fin n),freshSum n j e φ)=
    ((n-j.val:ℕ):ℝ)*(∑e:Equiv.Perm (Fin n),φ (maskAt n j e) (e j)):=by
  simp only [fresh_reindex]
  rw [Finset.sum_comm]
  calc
    _= ∑ _a ∈ Ici j, (∑e:Equiv.Perm (Fin n),φ (maskAt n j e) (e j)):=by
      apply Finset.sum_congr rfl
      intro a ha
      exact swap_next_rank j a (mem_Ici.mp ha) φ
    _=_:=by simp [Fin.card_Ici,nsmul_eq_mul]

theorem all_held_zero (n:ℕ)(e:Equiv.Perm (Fin n))(φ:(Fin n→Bool)→Fin n→ℝ):
    freshSum n n e φ=0:=by
  unfold freshSum
  apply Finset.sum_eq_zero
  intro i _
  simp [maskAt,(e.symm i).isLt]

/-- Exact early-term Fubini with no rank asymptotic, n+1 core points. -/
theorem early_rank_fubini (n:ℕ)(t:ℝ)(φ:(Fin (n+1)→Bool)→Fin (n+1)→ℝ) :
    (∑k:Fin (n+2),mass (n+1) k t *
      (∑e:Equiv.Perm (Fin (n+1)),freshSum (n+1) k e φ))=
    (1-t)*∑j:Fin (n+1),dens n j t *
      (∑e:Equiv.Perm (Fin (n+1)),φ (maskAt (n+1) j e) (e j)):=by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last,all_held_zero,Finset.sum_const_zero,mul_zero,add_zero,Fin.val_castSucc]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [genuine_rank_next]
  have h:=early_identity n j (Nat.le_of_lt_succ j.isLt) t
  linear_combination (∑ e:Equiv.Perm (Fin (n+1)),φ (maskAt (n+1) j e) (e j))*h

/-- Collection over actual mask atoms, applicable to any native moment. -/
theorem mask_weighted_sum (n:ℕ)(t:ℝ)(G:(Fin n→Bool)→ℝ) :
    (∑d:Fin n→Bool, t^(heldCount d)*(1-t)^(n-heldCount d)*G d)=
    ∑k ∈ range (n+1), mass n k t / n.factorial *
      (∑ e:Equiv.Perm (Fin n),G (maskAt n k e)):=by
  simp_rw [←independent_mask_probability n t]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h :(∑ d:Fin n→Bool, (Fintype.card {e:Equiv.Perm (Fin n)//maskAt n k e=d}:ℝ)*G d)=
      ∑ e:Equiv.Perm (Fin n),G (maskAt n k e):=by
    calc
      _=∑d,∑e:{e:Equiv.Perm (Fin n)//maskAt n k e=d},G (maskAt n k e.1):=by
        apply Finset.sum_congr rfl
        intro d _
        calc
          _=∑ _e:{e:Equiv.Perm (Fin n)//maskAt n k e=d},G d:=by simp [nsmul_eq_mul]
          _=_:=by
            apply Finset.sum_congr rfl
            intro e _
            rw [e.property]
      _=_:=Fintype.sum_fiberwise (maskAt n k) (fun e=>G (maskAt n k e))
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem rank_surv_finite (n:ℕ)(j:Fin (n+1))(t:ℝ):
    (∑k:Fin (n+2),if k.val≤j.val then mass (n+1) k t else 0)=surv n j t:=by
  rw [Fin.sum_univ_eq_sum_range (fun k=>if k≤j.val then mass (n+1) k t else 0),
    surv_eq,←Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_range]
  have:=j.isLt
  omega

/-- Actual posterior/order mean after K reveals, not just a bound by the
unconditioned profile. The moment is allowed to depend on the entire order. -/
theorem late_rank_fubini (n:ℕ)(t:ℝ)(F:Equiv.Perm (Fin (n+1))→Fin (n+1)→ℝ):
    (∑k:Fin (n+2),mass (n+1) k t *
      (∑j:Fin (n+1), if k.val≤j.val then (∑e:Equiv.Perm (Fin (n+1)),F e j) else 0))
      =∑j:Fin (n+1),surv n j t * (∑e:Equiv.Perm (Fin (n+1)),F e j):=by
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←rank_surv_finite,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h:k.val≤j.val <;> simp [h]

#print axioms mask_weighted_sum
#print axioms late_rank_fubini
#print axioms genuine_rank_next
#print axioms early_rank_fubini
end FranklRecovery.Rank
