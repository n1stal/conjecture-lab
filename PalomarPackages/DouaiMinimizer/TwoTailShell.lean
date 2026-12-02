module
public import NearGreedyShell
@[expose] public section
namespace DouaiSharp
open Finset

theorem scalar_two_tail {L H D x y:ℝ}(hL:6≤L)(hH:H=L*(L+1))
    (hD:0≤D)(hsmall:D<1/(H*(L-2)))(hx:0<x)(hy:0<y)(hxy:y≤x)
    (hsum:x+y=1/H+D)(hhigh:(2/(L+1)-D)*D<x^2+y^2+1/H^2):
    D<2*x/(L+1):=by
  let t:ℝ:=1/H
  let s:ℝ:=L+1
  have hs:0<s:=by dsimp [s];linarith
  have hHp:0<H:=by rw [hH];positivity
  have ht:0<t:=by dsimp [t];positivity
  have hLt:0<L-2:=by linarith
  have htL: t*L*s=1:=by dsimp [t,s];rw [hH];field_simp
  have hsmall':D*(L-2)<t:=by
    apply (lt_div_iff₀ hHp).2
    have h:= (lt_div_iff₀ (mul_pos hHp hLt)).mp hsmall
    nlinarith only [h]
  have hsum':x+y=t+D:=hsum
  have hxt:t≤2*x:=by linarith
  have hnorm:x^2+y^2≤x*(t+D):=by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hxy)]
  have hineq:(3*t+D)*s≤4/s-2*D:=by
    -- Equivalent to (L-3)t ≥ (L+3)D.
    have h1:(L+3)≤(L-3)*(L-2):=by nlinarith [sq_nonneg (L-6)]
    have h2:(L+3)*D≤(L-3)*t:=calc
      _≤((L-3)*(L-2))*D:=mul_le_mul_of_nonneg_right h1 hD
      _=(L-3)*(D*(L-2)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hsmall'.le (by linarith)
    have h3:1/s=t*L:=by
      apply (div_eq_iff (ne_of_gt hs)).2
      nlinarith only [htL]
    rw [show 4/s=4*(1/s) by ring,h3]
    dsimp [s]
    nlinarith only [h2]
  by_contra! bad
  have hbad:2*x≤D*s:=(div_le_iff₀ hs).mp bad
  have hp:0≤2/s-D:=by
    have hineq2:0≤4/s-2*D:=hineq.trans' (mul_nonneg (by positivity) hs.le)
    rw [show 4/s=2*(2/s) by ring] at hineq2
    linarith
  have hprod: (3*t+D)*x ≤ (2/s-D)*D:=by
    apply (le_of_mul_le_mul_right ?_ hs)
    calc
      (3*t+D)*x*s = ((3*t+D)*s)*x:=by ring
      _ ≤ (4/s-2*D)*x:=mul_le_mul_of_nonneg_right hineq hx.le
      _ = (2/s-D)*(2*x):=by ring
      _ ≤ (2/s-D)*(D*s):=mul_le_mul_of_nonneg_left hbad hp
      _ = (2/s-D)*D*s:=by ring
  have htail2:t^2≤2*x*t:=by nlinarith [mul_le_mul_of_nonneg_right hxt ht.le]
  have hhigh':(2/s-D)*D<x^2+y^2+t^2:=by simpa [s,t,div_pow] using hhigh
  nlinarith only [hprod,hnorm,htail2,hhigh']

theorem high_two_tail {k:ℕ}(hk:3≤k)(b:ℕ→ℝ)(hb:∀i≤k+1,0<b i)
    (ho:∀i<k+1,b (i+1)≤b i)(ht:pref b (k+2)=1)
    (base:∀i<k,b i≤term i)(high:cut k<∑i∈range (k+2),(b i)^2):
    pref term k-pref b k < 2*b k/((den (k-1):ℝ)+1):=by
  let D:ℝ:=pref term k-pref b k
  let L:ℝ:=den (k-1)
  let H:ℝ:=den k
  have hL:6≤L:=by dsimp [L];exact_mod_cast den_mono (show 2≤k-1 by omega)
  have hH:H=L*(L+1):=by
    obtain ⟨m,rfl⟩ : ∃m,k=m+1:=⟨k-1,by omega⟩
    simp [H,L,den]
  have hD:0≤D:=sub_nonneg.mpr (sum_le_sum (fun i hi=>base i (mem_range.mp hi)))
  have T:=high_tail_shell_strengthened hk (show k≤k+1 by omega) b hb ho ht base high
  have hsmall:D<1/(H*(L-2)):=T.2.1
  have hsum:b k+b (k+1)=1/H+D:=by
    dsimp [D,H]
    rw [term_pref]
    rw [pref_succ,pref_succ] at ht
    linarith
  have hhigh:(2/(L+1)-D)*D<(b k)^2+(b (k+1))^2+1/H^2:=by
    have E:=T.2.2
    change (2/(L+1)-D)*D≤_ at E
    rw [sum_range_succ,sum_range_succ] at high
    change (∑i∈range k,(term i)^2)-1/H^2 < _ at high
    linarith
  exact scalar_two_tail hL hH hD hsmall (hb k (by omega)) (hb (k+1) le_rfl) (ho k (by omega)) hsum hhigh

#print axioms high_two_tail
end DouaiSharp
