module
public import TailStructure
public import MonotoneProduct
@[expose] public section
namespace DouaiSharp
open Finset

theorem two_tail_headloss_scalar {L H D x y:ℝ}(hL:6≤L)(hH:H=L*(L+1))
    (hD:0≤D)(small:D<1/(H*(L-2)))(hx:0<x)(hy:0<y)(hxy:y≤x)
    (hsum:x+y=1/H+D)(big:x/(L+1)≤D):
    x^2+y^2≤(2/(L+1)-D)*D:=by
  let t:ℝ:=1/H
  let s:ℝ:=L+1
  have hs:0<s:=by dsimp [s];linarith
  have hp:0<H:=by rw [hH];positivity
  have hLt:0<L-2:=by linarith
  have ht:0<t:=by dsimp [t];positivity
  have htL:t*L*s=1:=by dsimp [t,s];rw [hH];field_simp
  have hsmall:D*(L-2)<t:=by
    apply (lt_div_iff₀ hp).2
    have h:=(lt_div_iff₀ (mul_pos hp hLt)).mp small
    nlinarith only [h]
  have hnorm:x^2+y^2≤x*(t+D):=by
    change x+y=t+D at hsum
    nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hxy)]
  have h1:L+2≤(L-1)*(L-2):=by nlinarith [sq_nonneg (L-6)]
  have h2:(L+2)*D≤(L-1)*t:=calc
    _≤((L-1)*(L-2))*D:=mul_le_mul_of_nonneg_right h1 hD
    _=(L-1)*(D*(L-2)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hsmall.le (by linarith)
  have e:1/s=t*L:=(div_eq_iff hs.ne').2 (by nlinarith only [htL])
  have h3:s*(t+D)≤2/s-D:=by
    rw [show 2/s=2*(1/s) by ring,e]
    dsimp [s]
    nlinarith only [h2]
  change x/s≤D at big
  have he:x≤D*s:=(div_le_iff₀ hs).1 big
  calc
    _≤x*(t+D):=hnorm
    _≤(D*s)*(t+D):=mul_le_mul_of_nonneg_right he (by positivity)
    _=(s*(t+D))*D:=by ring
    _≤_:=mul_le_mul_of_nonneg_right h3 hD

theorem high_two_tail_bound {k:ℕ}(hk:3≤k)(b:ℕ→ℝ)(hb:∀i≤k+1,0<b i)
    (ho:∀i<k+1,b (i+1)≤b i)(ht:pref b (k+2)=1)
    (base:∀i<k,b i≤term i)(high:cut k<∑i∈range (k+2),(b i)^2):
    (∑i∈range (k+2),(b i)^2)-cut k≤41/(16*(den k:ℝ)^2) ∧
    (1/(2*(den k:ℝ)^2)≤∏i∈range (k+1),b i) ∧
    (b k/((den (k-1):ℝ)+1)≤pref term k-pref b k →
      (∑i∈range (k+2),(b i)^2)-cut k≤1/(den k:ℝ)^2):=by
  let L:ℝ:=den (k-1)
  let H:ℝ:=den k
  let D:ℝ:=pref term k-pref b k
  let t:ℝ:=1/H
  let R:ℝ:=b k+b (k+1)
  have hL:6≤L:=by dsimp [L];exact_mod_cast den_mono (show 2≤k-1 by omega)
  have hH:H=L*(L+1):=by
    obtain ⟨m,rfl⟩ : ∃m,k=m+1:=⟨k-1,by omega⟩
    simp [H,L,den]
  have hp:0<H:=by rw [hH];positivity
  have hL2:0<L-2:=by linarith
  have htpos:0<t:=by dsimp [t];positivity
  have hD:0≤D:=sub_nonneg.mpr (sum_le_sum (fun i hi=>base i (mem_range.mp hi)))
  have HR:R=t+D:=by
    dsimp [R,t,D,H]
    rw [term_pref]
    rw [pref_succ,pref_succ] at ht
    linarith
  have T:=high_tail_shell_strengthened hk (show k≤k+1 by omega) b hb ho ht base high
  have hsmall:D<1/(H*(L-2)):=T.2.1
  have small':D*(L-2)<t:=by
    apply (lt_div_iff₀ hp).2
    have e:=(lt_div_iff₀ (mul_pos hp hL2)).mp hsmall
    nlinarith only [e]
  have D4:4*D<t:=by
    have e:=mul_nonneg hD (show 0≤L-6 by linarith)
    nlinarith only [e,small']
  have R4:R≤5/4*t:=by linarith
  have HR0:0≤R:=by rw [HR];positivity
  have hR2:R^2≤(5/4*t)^2:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr R4) (show 0≤5/4*t+R by positivity)]
  have hle:(∑i∈range k,(b i)^2)≤∑i∈range k,(term i)^2:=by
    apply sum_le_sum
    intro i hi
    have I:=mem_range.mp hi
    nlinarith [mul_nonneg (sub_nonneg.mpr (base i I)) (show 0≤term i+b i by positivity [term_pos i,hb i (by omega)])]
  have loss:=T.2.2
  change (2/(L+1)-D)*D≤_ at loss
  have sumform:(∑i∈range (k+2),(b i)^2)=(∑i∈range k,(b i)^2)+(b k)^2+(b (k+1))^2:=by rw [sum_range_succ,sum_range_succ]
  have cutform:cut k=(∑i∈range k,(term i)^2)-t^2:=by
    unfold cut pref t H;rw [div_pow,one_pow]
  rw [sumform,cutform]
  have ta:(b k)^2+(b (k+1))^2≤R^2:=by
    dsimp [R]; nlinarith [mul_nonneg (hb k (by omega)).le (hb (k+1) le_rfl).le]
  refine ⟨?_,?_,?_⟩
  · change _≤41/(16*H^2)
    have e:41/(16*H^2)=41/16*t^2:=by dsimp [t];ring
    rw [e]
    nlinarith only [hle,ta,hR2]
  · have sumdelta:∑i∈range k,(term i-b i)=D:=by simp [D,pref,sum_sub_distrib]
    have Hr (i:ℕ)(hi:i<k):R≤b i:=by
      have W:=T.1 i hi
      change (H+2)*b i>H*term i at W
      have Ht: H*term i≥L:=by
        have bnd:1/(L+1)≤term i:=term_antitone (show i≤k-1 by omega)
        have e:H*(1/(L+1))=L:=by rw [hH];field_simp
        rw [←e]
        exact mul_le_mul_of_nonneg_left bnd hp.le
      have H42:42≤H:=by nlinarith [sq_nonneg (L-6)]
      have e1:H*t=1:=by dsimp [t];field_simp
      have te: t≤1/42:=by
        dsimp [t]
        exact one_div_le_one_div_of_le (by norm_num) H42
      by_contra! h
      have q1: (H+2)*R < 2*(H+2)*t:=by
        have e:R<2*t:=by linarith
        nlinarith [mul_lt_mul_of_pos_left e (show 0<H+2 by positivity)]
      have q2: (H+2)*b i<(H+2)*R:=mul_lt_mul_of_pos_left h (by positivity)
      nlinarith only [W,Ht,q1,q2,e1,te,hL]
    have tr:=prod_transfer (range k) b term t htpos.le
      (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le)
      (fun i hi=>base i (mem_range.mp hi))
      (fun i hi=>by rw [sumdelta,←HR];exact Hr i (mem_range.mp hi))
    rw [term_prod,sumdelta,←HR] at tr
    change t*t≤R*∏i∈range k,b i at tr
    have hp':0≤∏i∈range k,b i:=prod_nonneg (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le)
    have hrx:R≤2*b k:=by dsimp [R];linarith [ho k (by omega)]
    have tr2:=mul_le_mul_of_nonneg_right hrx hp'
    have eq:1/(2*H^2)=t*t/2:=by dsimp [t];ring
    change 1/(2*H^2)≤_
    rw [eq,prod_range_succ]
    nlinarith only [tr,tr2]
  · intro big
    change b k/(L+1)≤D at big
    have hsum:b k+b (k+1)=1/H+D:=HR
    have q:=two_tail_headloss_scalar hL hH hD hsmall (hb k (by omega)) (hb (k+1) le_rfl) (ho k (by omega)) hsum big
    change _≤1/H^2
    have e:1/H^2=t^2:=by dsimp [t];ring
    rw [e]
    nlinarith only [q,loss]

#print axioms high_two_tail_bound
end DouaiSharp
