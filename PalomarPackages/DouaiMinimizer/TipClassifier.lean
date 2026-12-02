module
public import CornerBalance
public import TipIndependence
public import HighTailLoss
public import CircuitVolume
@[expose] public section
namespace DouaiSharp
open Finset DouaiVariance

def IsTip {k n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(i:ℕ)(v:V):Prop:=
  primalSlack u x v i=syl i ∧ ∀j<k,j≠i→primalSlack u x v j=0

theorem same_tip_slack_eq {k:ℕ}{V:Type*}(u:ℕ→Fin (k+1)→ℤ)(x:V→Fin (k+1)→ℤ)
    (b:ℕ→ℝ)(hb:∀i≤k+1,0<b i)(ht:pref b (k+2)=1)
    (haff:AffineIndependent ℝ (fun i:Fin (k+2)=>realVec (u i)))
    (hbal:∀j,∑i∈range (k+2),b i*(u i j:ℝ)=0)
    (hw:∀i≤k+1,∀v,dotZ (u i) (x v)≤1)
    (i:ℕ)(_hi:i<k)(v w:V)(hv:IsTip (k:=k) u x i v)(hw':IsTip (k:=k) u x i w)
    (hlarge:primalSlack u x v k=primalSlack u x w k):x v=x w:=by
  let A:Matrix (Fin (k+1)) (Fin (k+1)) ℝ:=fun j t=>(u j t:ℝ)
  have hdet:A.det≠0:=DouaiBarycentric.circuit_rows_det_nonzero (fun j:Fin (k+2)=>u j) (fun j:Fin (k+2)=>b j)
    (fun j=>hb j (by have:=j.isLt;omega))
    ((Fin.sum_univ_eq_sum_range b (k+2)).trans ht)
    (fun j=>(Fin.sum_univ_eq_sum_range (fun i=>b i*(u i j:ℝ)) (k+2)).trans (hbal j)) haff
  apply realVec_inj
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  funext j
  change ∑t:Fin (k+1),(u j t:ℝ)*(x v t:ℝ)=∑t:Fin (k+1),(u j t:ℝ)*(x w t:ℝ)
  rw [←dotZ_real,←dotZ_real]
  have E:primalSlack u x v j=primalSlack u x w j:=by
    by_cases eq:(j:ℕ)=k
    · simpa [eq] using hlarge
    · have hj:(j:ℕ)<k:=by have:=j.isLt;omega
      by_cases e:(j:ℕ)=i
      · simp [e,hv.1,hw'.1]
      · rw [hv.2 _ hj e,hw'.2 _ hj e]
  have ev:=primalSlack_real u x v j (hw _ (by have:=j.isLt;omega) v)
  have ew:=primalSlack_real u x w j (hw _ (by have:=j.isLt;omega) w)
  rw [E] at ev
  linarith

theorem actual_tip_classification {k:ℕ}{V:Type*}(hk:3≤k)
    (u:ℕ→Fin (k+1)→ℤ)(x:V→Fin (k+1)→ℤ)(b:ℕ→ℝ)
    (hb:∀i≤k+1,0<b i)(ht:pref b (k+2)=1)
    (haff:AffineIndependent ℝ (fun i:Fin (k+2)=>realVec (u i)))
    (hbal:∀j,∑i∈range (k+2),b i*(u i j:ℝ)=0)
    (hw:∀i≤k+1,∀v,dotZ (u i) (x v)≤1)
    (base:∀j<k,b j≤term j)
    (small:pref term k-pref b k < 2*b k/((den (k-1):ℝ)+1)):
    ((∀i<k,∀v w:V,IsTip (k:=k) u x i v→IsTip (k:=k) u x i w→x v=x w) ∨
      ∃v w:V,IsTip (k:=k) u x (k-1) v ∧ IsTip (k:=k) u x (k-1) w ∧ x v≠x w ∧
      primalSlack u x v k=0 ∧ primalSlack u x w k=1) ∧
    ((∃i<k,∃v:V,IsTip (k:=k) u x i v∧0<primalSlack u x v k) →
      b k/((den (k-1):ℝ)+1)≤pref term k-pref b k):=by
  have bounds(i:ℕ)(hi:i<k)(v:V)(hv:IsTip (k:=k) u x i v):=
    actual_two_tail_corner_small hk u x b hb ht hbal hw base small v i hi hv.1 hv.2
  refine ⟨?_,?_⟩
  · by_cases all:∀i<k,∀v w:V,IsTip (k:=k) u x i v→IsTip (k:=k) u x i w→x v=x w
    · exact Or.inl all
    push Not at all
    obtain ⟨i,hi,v,w,hv,hw',hne⟩:=all
    have hslack:primalSlack u x v k≠primalSlack u x w k:=by
      intro e
      exact hne (same_tip_slack_eq u x b hb ht haff hbal hw i hi v w hv hw' e)
    have h1:=bounds i hi v hv
    have h2:=bounds i hi w hw'
    have e:i=k-1:=by
      by_contra! ne
      have hlt:i<k-1:=by omega
      exact hslack ((h1.2 hlt).trans (h2.2 hlt).symm)
    subst i
    right
    by_cases ee:primalSlack u x v k=0
    · exact ⟨v,w,hv,hw',hne,ee,by omega⟩
    · exact ⟨w,v,hw',hv,Ne.symm hne,by omega,by omega⟩
  · rintro ⟨i,hi,v,hv,hpos⟩
    have H:=actual_two_tail_data u x b ht hbal hw v i hi hv.1 hv.2
    have hh:0≤b (k+1)*(primalSlack u x v (k+1):ℝ):=
      mul_nonneg (hb _ le_rfl).le (Nat.cast_nonneg _)
    have h1:b k≤(syl i:ℝ)*(term i-b i):=by
      have q:1≤(primalSlack u x v k:ℝ):=by exact_mod_cast (show 1≤primalSlack u x v k by omega)
      nlinarith only [H,hh,mul_le_mul_of_nonneg_left q (hb k (by omega)).le]
    have diff:=head_delta_le hi b base
    have t:0≤pref term k-pref b k:=sub_nonneg.mpr (sum_le_sum (fun j hj=>base j (mem_range.mp hj)))
    have s:0<(syl i:ℝ):=by exact_mod_cast syl_pos i
    apply (div_le_iff₀ (show 0<(den (k-1):ℝ)+1 by positivity)).2
    calc
      _≤_:=h1
      _≤(syl i:ℝ)*(pref term k-pref b k):=mul_le_mul_of_nonneg_left diff s.le
      _≤_:=by
        rw [mul_comm (pref term k-pref b k)]
        exact mul_le_mul_of_nonneg_right (syl_bound hi) t

#print axioms actual_tip_classification
end DouaiSharp
