import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace EBMagic
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
abbrev G:=Fin 7→ZMod 2
def d:ℕ:=128
lemma card_G:Fintype.card G=d:=by norm_num[d,G,Fintype.card_fun]
lemma zmod2_cases (x:ZMod 2):x=0∨x=1:=(by decide : ∀ x:ZMod 2,x=0∨x=1) x
@[simp] lemma add_self (x:G):x+x=0:=by
  funext i
  change x i+x i=0
  exact (by decide : ∀ a:ZMod 2,a+a=0) (x i)
lemma add_cancel_two (x y:G):x+y+y=x:=by rw[add_assoc,add_self,add_zero]
lemma sum_shift {R:Type*}[AddCommMonoid R](f:G→R)(a:G):(∑x:G,f (x+a))=∑x:G,f x:=by
  exact Equiv.sum_comp (Equiv.addRight a) f
def dot (x y:G):ZMod 2:=∑ i:Fin 7,x i*y i
lemma dot_comm (x y:G):dot x y=dot y x:=by simp only[dot,mul_comm]
@[simp] lemma dot_zero_right (x:G):dot x 0=0:=by simp[dot]
@[simp] lemma dot_zero_left (x:G):dot 0 x=0:=by simp[dot]
lemma dot_add_right (x y z:G):dot x (y+z)=dot x y+dot x z:=by simp[dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma dot_add_left (x y z:G):dot (x+y) z=dot x z+dot y z:=by simp[dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
def chZ (x y:G):ℤ:=if dot x y=0 then 1 else -1
noncomputable def ch (x y:G):ℝ:=chZ x y
lemma ch_comm (x y:G):ch x y=ch y x:=by rw[ch,ch,chZ,chZ,dot_comm x y]
lemma ch_sign (x y:G):ch x y=1∨ch x y= -1:=by unfold ch chZ;split <;> simp
@[simp] lemma ch_zero_right (x:G):ch x 0=1:=by simp[ch,chZ]
@[simp] lemma ch_zero_left (x:G):ch 0 x=1:=by simp[ch,chZ]
lemma ch_sq (x y:G):ch x y*ch x y=1:=by rcases ch_sign x y with h|h <;> rw[h] <;> norm_num
lemma ch_add_right (x y z:G):ch x (y+z)=ch x y*ch x z:=by
  unfold ch chZ
  rw[dot_add_right]
  have h2:(1:ZMod 2)+1=0:=by decide
  rcases zmod2_cases (dot x y) with h|h <;> rcases zmod2_cases (dot x z) with k|k <;>
    simp[h,k,h2]
lemma ch_add_left (x y z:G):ch (x+y) z=ch x z*ch y z:=by
  rw[ch_comm (x+y) z,ch_add_right,ch_comm z x,ch_comm z y]
lemma sum_ch_right (x:G):(∑ y:G,ch x y)=if x=0 then (128:ℝ) else 0:=by
  classical
  by_cases hx:x=0
  · subst x;simp[Finset.sum_const,Finset.card_univ,card_G,d]
  · simp only[hx,ite_false]
    obtain ⟨i,hi⟩:∃ i:Fin 7,x i≠0:=by
      by_contra! h
      apply hx
      funext j
      exact h j
    let y:G:=fun j=>if j=i then 1 else 0
    have hx1:x i=1:=(zmod2_cases (x i)).resolve_left hi
    have hd:dot x y=1:=by
      unfold dot y
      rw[Finset.sum_eq_single i]
      · simp[hx1]
      · intro j _ hj;simp[hj]
      · simp
    have hy:ch x y= -1:=by simp[ch,chZ,hd]
    have he:(∑ z:G,ch x (z+y))=∑ z:G,ch x z:=sum_shift (fun z=>ch x z) y
    simp_rw[ch_add_right,hy,←Finset.sum_mul] at he
    linarith
lemma sum_ch_left (x:G):(∑ y:G,ch y x)=if x=0 then (128:ℝ) else 0:=by
  calc
    _=∑y:G,ch x y:=Finset.sum_congr rfl (fun y _=>ch_comm y x)
    _=_:=sum_ch_right x
noncomputable def walsh (f:G→ℝ)(z:G):ℝ:=∑x:G,ch z x*f x
lemma walsh_twice (f:G→ℝ)(x:G):walsh (walsh f) x=128*f x:=by
  unfold walsh
  simp_rw[Finset.mul_sum]
  rw[Finset.sum_comm]
  have h (v:G):(∑z:G,ch x z*(ch z v*f v))=(if x=v then 128 else 0)*f v:=by
    calc
      _=(∑z:G,ch z (x+v))*f v:=by
        rw[Finset.sum_mul]
        apply Finset.sum_congr rfl;intro z _
        rw[ch_add_right,ch_comm z x];ring
      _=_:=by
        rw[sum_ch_left]
        have he:x+v=0↔x=v:=by
          constructor
          · intro h
            have hv:=congrArg (fun a:G=>a+v) h
            simpa[add_cancel_two] using hv
          · intro h;rw[h,add_self]
        simp only[he]
  simp_rw[h,ite_mul,zero_mul]
  rw[Finset.sum_eq_single x]
  · simp
  · intro v _ hv;have hv':x≠v:=Ne.symm hv;simp[hv']
  · simp
lemma walsh_adjoint (f g:G→ℝ):(∑z:G,f z*walsh g z)=∑z:G,walsh f z*g z:=by
  unfold walsh
  simp_rw[Finset.mul_sum,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro z _
  apply Finset.sum_congr rfl;intro x _
  rw[ch_comm x z];ring
lemma walsh_inner (f g:G→ℝ):(∑z:G,walsh f z*walsh g z)=128*(∑x:G,f x*g x):=by
  rw[walsh_adjoint (walsh f) g]
  simp_rw[walsh_twice,mul_assoc,←Finset.mul_sum]
lemma walsh_parseval (f:G→ℝ):(∑z:G,walsh f z*walsh f z)=128*(∑x:G,f x*f x):=walsh_inner f f
lemma walsh_shift (f:G→ℝ)(t z:G):walsh (fun x=>f (x+t)) z=ch z t*walsh f z:=by
  unfold walsh
  calc
    _=∑x:G,ch z (x+t)*f (x+t+t):=(sum_shift (fun x=>ch z x*f (x+t)) t).symm
    _=_:=by
      simp_rw[add_cancel_two,ch_add_right,show ∀ a b q:ℝ,(a*b)*q=b*(a*q) by intros;ring,←Finset.mul_sum]
lemma walsh_autocorr (f:G→ℝ)(t:G):(∑x:G,f x*f (x+t))=(1/128)*(∑z:G,ch z t*(walsh f z)^2):=by
  have h:=walsh_inner f (fun x=>f (x+t))
  simp_rw[walsh_shift] at h
  have ht (z:G):walsh f z*(ch z t*walsh f z)=ch z t*(walsh f z)^2:=by ring
  simp_rw[ht] at h
  linarith
#print axioms walsh_autocorr
end EBMagic
