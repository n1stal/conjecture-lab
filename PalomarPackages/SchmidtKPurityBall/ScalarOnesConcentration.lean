module
public import OptimizedPerturbationGap

@[expose] public section
open Finset
open scoped BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 700000
variable {K:Type*}[DecidableEq K]

def defectConstant(k:ℕ):ℝ:=4*(k:ℝ)^4+2*(k:ℝ)^2
theorem defectConstant_nonneg(k:ℕ):0≤defectConstant k:=by unfold defectConstant;positivity

theorem threshold_card_matches (s:Finset K)(x:K→ℝ)(m:ℕ)(L E:ℝ)
    (hx:∀i∈s,x i≤1)(hL:L=∑i∈s,x i^2)
    (hE:∑i∈s,x i^2*(1-x i)≤E)
    (hsmall:|L-(m:ℝ)|+8*E<1):
    (thresholdOnes s x).card=m:=by
  let w:=thresholdOnes s x
  have h:=thresholdOnes_count_error s x hx
  rw [←hL] at h
  have hb:|L-(w.card:ℝ)|≤8*E:=h.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  have u1:((w.card:ℝ))<(m:ℝ)+1:=by
    have e1:=le_abs_self (L-(m:ℝ))
    have e2:((w.card:ℝ))-L≤8*E:=by linarith [(abs_le.mp hb).1]
    linarith
  have u2:(m:ℝ)<(w.card:ℝ)+1:=by
    have e1:=neg_le_abs (L-(m:ℝ))
    have e2:L-(w.card:ℝ)≤8*E:=(abs_le.mp hb).2
    linarith
  have n1:w.card<m+1:=by exact_mod_cast u1
  have n2:m<w.card+1:=by exact_mod_cast u2
  change w.card=m
  omega

/-- A quantitative all-list concentration theorem, with cardinality exact
once the scalar margin is less than one. -/
theorem gamma_near_ones {k:ℕ}{s:Finset K}{x:K→ℝ}
    (hk:3≤k)(hs:k≤s.card)(hg:gamma k s x)(hn:∃i∈s,x i<0)(hx:∀i∈s,x i≤1)
    (L e:ℝ)(hL:L=∑i∈s,x i)(hB:L=∑i∈s,x i^2)
    (hLo:((k:ℝ)-1)≤L)(hHi:L≤(k:ℝ)-1+e)(he:0≤e)(he1:e≤1)
    (hsmall:e+8*defectConstant k*e<1):
    ∃w:Finset K,w⊆s∧w.card=k-1∧
      (∑i∈s,(x i-(if i∈w then 1 else 0))^2)≤2*defectConstant k*e:=by
  have hu:L≤(k:ℝ):=by linarith
  have h0:=gamma_balanced_defect_bound hk hs hg hn hx L hL hB hu
  change (∑i∈s,x i^2*(1-x i))≤defectConstant k*(L-((k:ℝ)-1)) at h0
  have hE:=h0.trans (mul_le_mul_of_nonneg_left (by linarith:L-((k:ℝ)-1)≤e) (defectConstant_nonneg k))
  let w:=thresholdOnes s x
  have hw:w⊆s:=filter_subset _ _
  have small:|L-((k-1:ℕ):ℝ)|+8*(defectConstant k*e)<1:=by
    rw [Nat.cast_sub (by omega:1≤k),Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr hLo)]
    linarith
  have wc:w.card=k-1:=threshold_card_matches s x _ L _ hx hB hE small
  have d:=thresholdOnes_sq_error s x hx
  exact ⟨w,hw,wc,d.trans (by nlinarith only [hE])⟩

theorem single_hot_distance (s:Finset K)(x:K→ℝ)(p:K)(hp:p∈s):
    (∑i∈s,(x i-(if i=p then 1 else 0))^2)=(∑i∈s,x i^2)+1-2*x p:=by
  rw [←sum_erase_add s (fun i=>(x i-(if i=p then 1 else 0))^2) hp,
      ←sum_erase_add s (fun i=>x i^2) hp]
  have e:(∑i∈s.erase p,(x i-(if i=p then 1 else 0))^2)=∑i∈s.erase p,x i^2:=by
    apply sum_congr rfl
    intro i hi
    simp [mem_erase.mp hi]
  rw [e]
  simp
  ring

/-- A squared gradient defect controls one-hot concentration when L≈1,
without a dimension-dependent cardinality estimate. -/
theorem gradient_one_hot (s:Finset K)(x:K→ℝ)(L Q:ℝ)
    (hL:L=∑i∈s,x i^2)(hLo:1≤L)(hx:∀i∈s,x i≤1)(hQ:0≤Q)
    (hg:∑i∈s,x i^2*(1-x i)^2≤Q):
    ∃p∈s,(∑i∈s,(x i-(if i=p then 1 else 0))^2)≤L-1+2*Real.sqrt Q:=by
  have hs:s.Nonempty:=by
    by_contra! h
    rw [h] at hL
    simp at hL
    linarith
  obtain ⟨p,hp,hmax⟩:=exists_max_image s x hs
  have hn:0≤1-x p:=sub_nonneg.mpr (hx p hp)
  have h:(1-x p)^2*L≤Q:=by
    rw [hL,Finset.mul_sum]
    apply le_trans _ hg
    apply sum_le_sum
    intro i hi
    have hd:1-x p≤1-x i:=sub_le_sub_left (hmax i hi) _
    have e: (1-x p)^2≤(1-x i)^2:=(sq_le_sq₀ hn (hn.trans hd)).mpr hd
    have e2:=mul_le_mul_of_nonneg_right e (sq_nonneg (x i))
    nlinarith only [e2]
  have h1:(1-x p)^2≤Q:=by
    calc _≤(1-x p)^2*L:=by nlinarith only [mul_le_mul_of_nonneg_left hLo (sq_nonneg (1-x p))]
         _≤_:=h
  have hp1:1-x p≤Real.sqrt Q:=(sq_le_sq₀ hn (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hQ])
  refine ⟨p,hp,?_⟩
  rw [single_hot_distance s x p hp,←hL]
  linarith
end
end SchmidtTwo
#print axioms SchmidtTwo.gamma_near_ones
#print axioms SchmidtTwo.gradient_one_hot
