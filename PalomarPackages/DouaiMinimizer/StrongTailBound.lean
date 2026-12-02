module
public import HighTailLoss
@[expose] public section
namespace DouaiSharp
open Finset

theorem high_two_tail_strong_bound {k:ℕ}(hk:3≤k)(b:ℕ→ℝ)(hb:∀i≤k+1,0<b i)
    (ho:∀i<k+1,b (i+1)≤b i)(ht:pref b (k+2)=1)
    (base:∀i<k,b i≤term i)(high:cut k<∑i∈range (k+2),(b i)^2):
    (∑i∈range (k+2),(b i)^2)-cut k≤2/(den k:ℝ)^2:=by
  let L:ℝ:=den (k-1)
  let H:ℝ:=den k
  let D:ℝ:=pref term k-pref b k
  let t:ℝ:=1/H
  let R:ℝ:=b k+b (k+1)
  have hL:6≤L:=by dsimp [L];exact_mod_cast den_mono (show 2≤k-1 by omega)
  have hH:H=L*(L+1):=by
    obtain ⟨m,rfl⟩:∃m,k=m+1:=⟨k-1,by omega⟩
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
  have D1:D≤t:=by
    have e:=mul_nonneg hD (show 0≤L-3 by linarith)
    nlinarith only [e,small']
  have HRsmall:R≤1/(L+1):=by
    have e:1/(L+1)=L*t:=by dsimp [t];rw [hH];field_simp
    rw [e]
    have f:=mul_nonneg htpos.le (show 0≤L-2 by linarith)
    nlinarith only [f,HR,D1]
  have Hloss:=T.2.2
  change (2/(L+1)-D)*D≤_ at Hloss
  have Htail:(b k)^2+(b (k+1))^2≤R^2:=by
    dsimp [R]
    nlinarith [mul_nonneg (hb k (by omega)).le (hb (k+1) le_rfl).le]
  have Hdef:R^2-(2/(L+1)-D)*D≤t^2:=by
    have E:0≤D*(1/(L+1)-R):=mul_nonneg hD (sub_nonneg.mpr HRsmall)
    rw [show 2/(L+1)=2*(1/(L+1)) by ring]
    rw [HR] at E ⊢
    nlinarith only [E]
  have sumform:(∑i∈range (k+2),(b i)^2)=(∑i∈range k,(b i)^2)+(b k)^2+(b (k+1))^2:=by rw [sum_range_succ,sum_range_succ]
  have cutform:cut k=(∑i∈range k,(term i)^2)-t^2:=by
    unfold cut pref t H;rw [div_pow,one_pow]
  rw [sumform,cutform]
  change _≤2/H^2
  rw [show 2/H^2=2*t^2 by dsimp [t];ring]
  linarith only [Hloss,Htail,Hdef]

#print axioms high_two_tail_strong_bound
end DouaiSharp
