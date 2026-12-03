module
public import SNkGammaRatio

@[expose] public section
open Polynomial Finset Set
open scoped BigOperators Polynomial
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K:Type*}[DecidableEq K]

theorem elementary_succ_erase (s:Finset K)(l:K→ℝ){i:K}(hi:i∈s)(j:ℕ):
    elementary s l (j+1)=elementary (s.erase i) l (j+1)+l i*elementary (s.erase i) l j:=by
  have e:=congrArg (fun p:ℝ[X]=>p.coeff (j+1)) (epoly_erase s l hi)
  simp only [epoly_coeff,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul] at e
  exact e

/-- Dimension-free quantitative effective-rank concentration inequality.
The degree parameter alone controls the coefficient-ratio constant. -/
theorem gamma_balanced_defect_bound {k:ℕ}{s:Finset K}{x:K→ℝ}
    (hk:3≤k)(hc:k≤s.card)(h:gamma k s x)
    (hn:∃i∈s,x i<0)(hm:∀i∈s,x i≤1)
    (L:ℝ)(hL:L=∑i∈s,x i)(hB:L=∑i∈s,x i^2)(hU:L≤(k:ℝ)):
    (∑i∈s,(x i)^2*(1-x i))≤(4*(k:ℝ)^4+2*(k:ℝ)^2)*(L-((k:ℝ)-1)):=by
  let n:=k-3
  let C:ℝ:=2*(k:ℝ)^2
  have n2:n+2=k-1:=by unfold n;omega
  have n3:n+3=k:=by omega
  have kr:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have Cn:0≤C:=by unfold C;positivity
  have ep:0<elementary s x (n+2):=by
    rw [n2];exact gamma_strict_prev (by omega) hc h hn
  have ekn:0≤elementary s x (n+3):=h _ (by omega)
  have lo(i:K)(hi:i∈s):-(k:ℝ)≤x i:=by
    have ax:(x i)^2≤L:=hB.symm ▸ single_le_sum (f:=fun j=>x j^2) (fun j _=>sq_nonneg _) hi
    by_contra! q
    have m: (k:ℝ)^2< (x i)^2:=by nlinarith only [mul_pos (sub_pos.mpr q) (by linarith:0< (k:ℝ)-x i)]
    nlinarith only [ax,hU,m,mul_nonneg (by linarith:0≤(k:ℝ)) (sub_nonneg.mpr kr)]
  have bound(i:K)(hi:i∈s):elementary s x (n+2)≤(C^2+C)*elementary (s.erase i) x n:=by
    let t:=s.erase i
    have ct:t.card=s.card-1:=card_erase_of_mem hi
    have gt:gamma (k-1) t x:=gamma_delete (by omega) hc hi h
    have tn:0≤elementary t x 1:=gt _ (by omega)
    have tu:elementary t x 1≤2*(k:ℝ):=by
      rw [elementary_one]
      have e:=sum_erase_add s x hi
      change (∑j∈t,x j)+x i=∑j∈s,x j at e
      linarith only [e,hL,hU,lo i hi]
    have cc:((k-1:ℕ):ℝ)*elementary t x 1≤C:=by
      have X:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast Nat.sub_le k 1
      calc
        _≤(k:ℝ)*(2*(k:ℝ)):=mul_le_mul X tu tn (by positivity)
        _=C:=by unfold C;ring
    have e1:=gamma_coefficient_ratio (by omega:k-1≤t.card) (by omega:n<k-1) gt
    have e2:=gamma_coefficient_ratio (by omega:k-1≤t.card) (by omega:n+1<k-1) gt
    have e1':elementary t x (n+1)≤C*elementary t x n:=e1.trans
      (mul_le_mul_of_nonneg_right cc (gt _ (by omega)))
    have e2':elementary t x (n+2)≤C^2*elementary t x n:=by
      calc
        _≤C*elementary t x (n+1):=e2.trans (mul_le_mul_of_nonneg_right cc (gt _ (by omega)))
        _≤C*(C*elementary t x n):=mul_le_mul_of_nonneg_left e1' Cn
        _=_:=by ring
    rw [show n+2=(n+1)+1 by omega,elementary_succ_erase s x hi]
    change elementary t x (n+2)+x i*elementary t x (n+1)≤_
    calc
      _≤elementary t x (n+2)+elementary t x (n+1):=
        add_le_add_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hm i hi) (gt _ (by omega))) _
      _≤C^2*elementary t x n+C*elementary t x n:=add_le_add e2' e1'
      _=_:=by ring
  have sl:(∑i∈s,(x i)^2*(1-x i))*elementary s x (n+2)≤(C^2+C)*
      ∑i∈s,(x i)^2*(1-x i)*elementary (s.erase i) x n:=by
    rw [Finset.sum_mul,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have e:=mul_le_mul_of_nonneg_left (bound i hi)
      (mul_nonneg (sq_nonneg (x i)) (sub_nonneg.mpr (hm i hi)))
    convert e using 1
    all_goals ring
  have recurrence:=balanced_coefficients s x n (hL.symm.trans hB)
  rw [←hL,n2,n3,Nat.cast_sub (by omega:1≤k)] at recurrence
  have sl2:(∑i∈s,(x i)^2*(1-x i)*elementary (s.erase i) x n)≤
      (L-((k:ℝ)-1))*elementary s x (n+2):=by
    rw [n2] at *
    simp only [Nat.cast_one] at recurrence
    nlinarith only [recurrence,mul_nonneg (by positivity:0≤(k:ℝ)) (show 0≤elementary s x k from h _ le_rfl)]
  have q: (∑i∈s,(x i)^2*(1-x i))*elementary s x (n+2)≤
      ((C^2+C)*(L-((k:ℝ)-1)))*elementary s x (n+2):=by
    calc
      _≤(C^2+C)*∑i∈s,(x i)^2*(1-x i)*elementary (s.erase i) x n:=sl
      _≤(C^2+C)*((L-((k:ℝ)-1))*elementary s x (n+2)):=
        mul_le_mul_of_nonneg_left sl2 (add_nonneg (sq_nonneg _) Cn)
      _=_:=by ring
  have q2:=le_of_mul_le_mul_right q ep
  unfold C at q2
  convert q2 using 1
  all_goals ring

def thresholdOnes (s:Finset K)(x:K→ℝ):Finset K:=s.filter (fun i=>1/2≤x i)
theorem thresholdOnes_sq_error (s:Finset K)(x:K→ℝ)(hm:∀i∈s,x i≤1):
    (∑i∈s,(x i-(if i∈thresholdOnes s x then 1 else 0))^2)≤
      2*∑i∈s,(x i)^2*(1-x i):=by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases h:1/2≤x i
  · have e:i∈thresholdOnes s x:=mem_filter.mpr ⟨hi,h⟩
    rw [ite_eq_left e]
    have u:0≤1-x i:=sub_nonneg.mpr (hm i hi)
    have v:0≤2*(x i)^2-(1-x i):=by nlinarith only [mul_nonneg (by linarith:0≤2*x i-1) (by linarith:0≤x i+1)]
    nlinarith only [mul_nonneg u v]
  · have e:i∉thresholdOnes s x:=fun e=>h (mem_filter.mp e).2
    rw [ite_eq_right e,sub_zero]
    nlinarith only [mul_nonneg (sq_nonneg (x i)) (by linarith:0≤2*(1-x i)-1)]

theorem thresholdOnes_count_error (s:Finset K)(x:K→ℝ)(hm:∀i∈s,x i≤1):
    |(∑i∈s,(x i)^2)-((thresholdOnes s x).card:ℝ)|≤
      8*∑i∈s,(x i)^2*(1-x i):=by
  let t:=thresholdOnes s x
  have hs:((t.card:ℕ):ℝ)=∑i∈s,(if i∈t then 1 else 0:ℝ):=by
    have ht:t⊆s:=filter_subset _ _
    rw [←Finset.sum_filter]
    have e:s.filter (fun i=>i∈t)=t:=by rw [filter_mem_eq_inter,Finset.inter_eq_right.mpr ht]
    rw [e];simp
  rw [show ((thresholdOnes s x).card:ℝ)=(t.card:ℝ) by rfl,hs,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases h:1/2≤x i
  · have e:i∈t:=mem_filter.mpr ⟨hi,h⟩
    rw [ite_eq_left e,abs_of_nonpos (by nlinarith only [mul_nonneg (by linarith [hm i hi]:0≤1-x i) (by linarith:0≤1+x i)])]
    have u:0≤1-x i:=sub_nonneg.mpr (hm i hi)
    have v:0≤8*(x i)^2-(1+x i):=by
      have r:1/4≤(x i)^2:=by nlinarith only [mul_nonneg (by linarith:0≤x i-1/2) (by linarith:0≤x i+1/2)]
      linarith [hm i hi]
    nlinarith only [mul_nonneg u v]
  · have e:i∉t:=fun e=>h (mem_filter.mp e).2
    rw [ite_eq_right e,sub_zero,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_nonneg (sq_nonneg (x i)) (by linarith:0≤8*(1-x i)-1)]

#print axioms gamma_balanced_defect_bound
#print axioms thresholdOnes_sq_error
#print axioms thresholdOnes_count_error
end
end SchmidtTwo
