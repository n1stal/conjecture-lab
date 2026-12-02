module
public import ActualShell
public import TailStructure
@[expose] public section
namespace DouaiSharp
open Finset DouaiVariance

theorem corner_tail_balance {d k n:ℕ}{V:Type*}(hkd:k≤d)(u:ℕ→Fin n→ℤ)
    (x:V→Fin n→ℤ)(b:ℕ→ℝ)(ht:pref b (d+1)=1)
    (hbal:∀j,∑i∈range (d+1),b i*(u i j:ℝ)=0)
    (hw:∀i≤d,∀v,dotZ (u i) (x v)≤1)
    (v:V)(i:ℕ)(hi:i<k)
    (hcorner:primalSlack u x v i=syl i)
    (hzero:∀j<k,j≠i→primalSlack u x v j=0):
    (∑j∈range (d+1) \ range k,b j*(primalSlack u x v j:ℝ))=
      (syl i:ℝ)*(term i-b i):=by
  have e:=primalSlack_total u x b ht hbal hw v
  have s: (∑j∈range (d+1) \ range k,b j*(primalSlack u x v j:ℝ))+
      (∑j∈range k,b j*(primalSlack u x v j:ℝ))=1:=by
    rw [sum_sdiff (range_mono (by omega))]
    exact e
  have H:(∑j∈range k,b j*(primalSlack u x v j:ℝ))=b i*(syl i:ℝ):=by
    rw [sum_eq_single i]
    · rw [hcorner]
    · intro j hj hjne
      rw [hzero j (mem_range.mp hj) hjne,Nat.cast_zero,mul_zero]
    · intro h;exact False.elim (h (mem_range.mpr hi))
  rw [H] at s
  nlinarith only [s,term_syl i]

theorem actual_single_tail_data {k n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(b:ℕ→ℝ)
    (ht:pref b (k+1)=1)(hbal:∀j,∑i∈range (k+1),b i*(u i j:ℝ)=0)
    (hw:∀i≤k,∀v,dotZ (u i) (x v)≤1)
    (corners:∀i<k,∃v,primalSlack u x v i=syl i ∧ ∀j<k,j≠i→primalSlack u x v j=0):
    ∃z:ℕ→ℕ,∀i<k,b k*(z i:ℝ)=(syl i:ℝ)*(term i-b i):=by
  classical
  let z:ℕ→ℕ:=fun i=>if h:i<k then primalSlack u x (Classical.choose (corners i h)) k else 0
  refine ⟨z,?_⟩
  intro i hi
  have hc:=Classical.choose_spec (corners i hi)
  have H:=corner_tail_balance (d:=k) (k:=k) le_rfl u x b ht hbal hw _ i hi hc.1 hc.2
  rw [show range (k+1) \ range k={k} by ext j;simp;omega,sum_singleton] at H
  simpa [z,hi] using H

theorem actual_two_tail_data {k n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(b:ℕ→ℝ)
    (ht:pref b (k+2)=1)(hbal:∀j,∑i∈range (k+2),b i*(u i j:ℝ)=0)
    (hw:∀i≤k+1,∀v,dotZ (u i) (x v)≤1)
    (v:V)(i:ℕ)(hi:i<k)
    (hcorner:primalSlack u x v i=syl i)
    (hzero:∀j<k,j≠i→primalSlack u x v j=0):
    b k*(primalSlack u x v k:ℝ)+b (k+1)*(primalSlack u x v (k+1):ℝ)=
      (syl i:ℝ)*(term i-b i):=by
  have H:=corner_tail_balance (d:=k+1) (k:=k) (by omega) u x b ht hbal hw v i hi hcorner hzero
  rw [show range (k+1+1) \ range k={k,k+1} by ext j;simp;omega,sum_insert (by simp),sum_singleton] at H
  exact H

theorem actual_two_tail_corner_small {k n:ℕ}{V:Type*}(hk:3≤k)(u:ℕ→Fin n→ℤ)
    (x:V→Fin n→ℤ)(b:ℕ→ℝ)(hb:∀i≤k+1,0<b i)
    (ht:pref b (k+2)=1)(hbal:∀j,∑i∈range (k+2),b i*(u i j:ℝ)=0)
    (hw:∀i≤k+1,∀v,dotZ (u i) (x v)≤1)
    (base:∀j<k,b j≤term j)
    (small:pref term k-pref b k < 2*b k/((den (k-1):ℝ)+1))
    (v:V)(i:ℕ)(hi:i<k)
    (hcorner:primalSlack u x v i=syl i)
    (hzero:∀j<k,j≠i→primalSlack u x v j=0):
    primalSlack u x v k≤1 ∧ (i<k-1→primalSlack u x v k=0):=by
  have he:=actual_two_tail_data u x b ht hbal hw v i hi hcorner hzero
  apply two_tail_large_integer hk hi b (hb k (by omega)) base small
  nlinarith only [he,mul_nonneg (hb (k+1) le_rfl).le (Nat.cast_nonneg (α:=ℝ) (primalSlack u x v (k+1)))]

#print axioms actual_two_tail_corner_small
end DouaiSharp
