module
public import MomentSupport
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*}[Fintype I][DecidableEq I]

lemma nodeDen_erase_other (s:Finset I)(y:I→ℝ)(i j:I)(hj:j∈s)(hij:i≠j):
    nodeDen s y i=(y i-y j)*nodeDen (s.erase j) y i:=by
  unfold nodeDen
  have hj':j∈s.erase i:=mem_erase.mpr ⟨hij.symm,hj⟩
  rw [←Finset.mul_prod_erase _ _ hj']
  have he:(s.erase i).erase j=(s.erase j).erase i:=by ext z;simp [and_left_comm]
  rw [he]

lemma h_factor_X (h:ℝ[X])(k:ℕ)(hk:1≤k)(hzero:h.eval 0=0)(hd:h.natDegree≤k):
    ∃ P:ℝ[X],h=X*P∧P.natDegree≤k-1:=by
  have hh:X∣h:=by
    rw [←sub_zero (X:ℝ[X]),←C_0,Polynomial.dvd_iff_isRoot]
    exact hzero
  obtain ⟨P,hP⟩:=hh
  refine ⟨P,hP,?_⟩
  by_cases hz:P=0
  · simp [hz]
  rw [hP,mul_comm X P,natDegree_mul_X hz] at hd
  omega

lemma h_factor_X_eval (h P:ℝ[X])(hP:h=X*P)(y:ℝ)(hy:y≠0):
    P.eval y=h.eval y/y:=by
  rw [hP,eval_mul,eval_X]
  field_simp

lemma residual_h_sign {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (i:I)(hi:i≠τ):0<h.eval (sqNodes r i)*r i:=by
  by_cases his:i=σ
  · subst i
    have hm:(0:ℝ)<m σ:=by exact_mod_cast H.mpos σ
    have ha:0<r τ:=by linarith [H.top]
    have hp:0<r τ/(m σ:ℝ):=div_pos ha hm
    have hn: h.eval 1< -1:=by nlinarith only [H.hmin,hp,H.cpos]
    simp [sqNodes,H.minval]
    linarith
  · change 0<h.eval ((r i)^2)*r i
    rw [H.hinner i hi his]
    exact mul_self_pos.mpr (H.nonzero i)

lemma nodeDen_top_pos (y:I→ℝ)(τ:I)(hmax:∀i≠τ,y i<y τ):
    0<nodeDen univ y τ:=by
  unfold nodeDen
  exact Finset.prod_pos (fun i hi=>sub_pos.mpr (hmax i (mem_erase.mp hi).1))

lemma residual_affine_root {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (hcard:Fintype.card I=k+2):
    ∃ lam t:ℝ,0<lam∧0<t∧t<1∧
      (∀i,(m i:ℝ)*(r i)^3*nodeDen univ (sqNodes r) i =lam*(sqNodes r i-t))∧
      (∀i≠τ,i≠σ→sqNodes r i<1):=by
  let y:=sqNodes r
  let w:I→ℝ:=fun i=>(m i:ℝ)*(r i)^3
  let s:Finset I:=univ.erase τ
  have hτ_ne_σ:=support_top_ne_min H
  obtain ⟨α,β,hL⟩:=affine_moment_weights univ y w H.inj k (by simp [hcard])
    (support_moment_weights H) τ σ (mem_univ τ) (mem_univ σ) hτ_ne_σ
  let L:I→ℝ:=fun i=>α*y i+β
  have hLi(i:I):w i*nodeDen univ y i=L i:=hL i (mem_univ i)
  have hTop:0<L τ:=by
    rw [←hLi τ]
    unfold w
    have hm:(0:ℝ)<m τ:=by exact_mod_cast H.mpos τ
    exact mul_pos (mul_pos hm (pow_pos (by linarith [H.top]) 3))
      (nodeDen_top_pos y τ (support_sq_lt_top H))
  obtain ⟨P,hP,hPd⟩:=h_factor_X h k H.kpos H.hzero H.hdegree
  have hs:s.card=k+1:=by simp [s,hcard]
  have hd:P.natDegree<s.card-1:=by rw [hs];have hk:=H.kpos;omega
  have hSum:=lagrange_zero s y H.inj P hd
  have hNegProd(i:I)(hi:i∈s): (P.eval (y i)/nodeDen s y i)*L i<0:=by
    have hit:i≠τ:=(mem_erase.mp hi).1
    have he:=residual_h_sign H i hit
    have hpy:0<P.eval (y i)*r i:=by
      rw [h_factor_X_eval h P hP (y i) (support_sq_pos H i).ne']
      have HH: h.eval (y i)/y i*r i=(h.eval (y i)*r i)/y i:=by ring
      rw [HH]
      exact div_pos he (support_sq_pos H i)
    have hD:nodeDen s y i≠0:=nodeDen_ne_zero s y H.inj i
    have hR:0<(m i:ℝ)*(r i)^2:=mul_pos
      (by exact_mod_cast H.mpos i) (support_sq_pos H i)
    have hFac:nodeDen univ y i=(y i-y τ)*nodeDen s y i:=
      nodeDen_erase_other univ y i τ (mem_univ τ) hit
    rw [←hLi i,hFac]
    have heq:P.eval (y i)/nodeDen s y i*(w i*((y i-y τ)*nodeDen s y i))=
      (P.eval (y i)*r i)*((m i:ℝ)*(r i)^2)*(y i-y τ):=by
      dsimp [w]
      field_simp [hD]
    rw [heq]
    exact mul_neg_of_pos_of_neg (mul_pos hpy hR) (sub_neg.mpr (support_sq_lt_top H i hit))
  have hsne:s.Nonempty:=⟨σ,mem_erase.mpr ⟨hτ_ne_σ.symm,mem_univ _⟩⟩
  have hexN:∃i∈s,L i<0:=by
    by_contra! hh
    have hneg:∀i∈s,P.eval (y i)/nodeDen s y i<0:=by
      intro i hi
      have hp:=hNegProd i hi
      by_contra! he
      exact (not_lt_of_ge (mul_nonneg he (hh i hi))) hp
    have hsneg:∑i∈s,P.eval (y i)/nodeDen s y i<0:=Finset.sum_neg hneg hsne
    linarith
  have hexP:∃i∈s,0<L i:=by
    by_contra! hh
    have hpos:∀i∈s,0<P.eval (y i)/nodeDen s y i:=by
      intro i hi
      have hp:=hNegProd i hi
      by_contra! he
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos he (hh i hi))) hp
    have hspos:0<∑i∈s,P.eval (y i)/nodeDen s y i:=Finset.sum_pos hpos hsne
    linarith
  obtain ⟨i,hi,hiN⟩:=hexN
  obtain ⟨j,hj,hjP⟩:=hexP
  have hiy:y i<y τ:=support_sq_lt_top H i (mem_erase.mp hi).1
  have hα:0<α:=by
    by_contra! h
    have hm:=mul_le_mul_of_nonpos_left hiy.le h
    dsimp [L] at hiN hTop
    linarith
  obtain ⟨z,hz,hmax⟩:=s.exists_max_image y hsne
  have hLz:0<L z:=by
    have HZ:=mul_le_mul_of_nonneg_left (hmax j hj) hα.le
    dsimp [L] at hjP ⊢
    linarith
  have hzτ:z≠τ:=(mem_erase.mp hz).1
  have hDz:0<nodeDen s y z:=by
    unfold nodeDen
    apply Finset.prod_pos
    intro i hi
    have hle:=hmax i (mem_erase.mp hi).2
    have hne:y i≠y z:=H.inj.ne (mem_erase.mp hi).1
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hDtot:nodeDen univ y z<0:=by
    rw [nodeDen_erase_other univ y z τ (mem_univ τ) hzτ]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (support_sq_lt_top H z hzτ)) hDz
  have hrz:r z<0:=by
    by_contra! hn
    have hw:0≤w z:=mul_nonneg (by positivity) (pow_nonneg hn _)
    have HZ:=mul_nonpos_of_nonneg_of_nonpos hw hDtot.le
    rw [hLi z] at HZ
    linarith
  have hyz:y z≤1:=by unfold y sqNodes;nlinarith [H.bound z,hrz]
  have hAll(i:I)(hi:i≠τ):y i≤1:=(hmax i (mem_erase.mpr ⟨hi,mem_univ i⟩)).trans hyz
  let t:= -β/α
  have ht0:0<t:=by
    apply div_pos _ hα
    have hiy0:=support_sq_pos H i
    dsimp [L] at hiN
    nlinarith [mul_pos hα hiy0]
  have htj:t<y j:=by
    apply (div_lt_iff₀ hα).mpr
    dsimp [L] at hjP
    linarith
  have ht1:t<1:=htj.trans_le (hAll j (mem_erase.mp hj).1)
  refine ⟨α,t,hα,ht0,ht1,?_,?_⟩
  · intro i
    rw [hLi i]
    dsimp [L,t]
    field_simp [hα.ne']
    ring
  · intro i hit his
    have Hle:=hAll i hit
    have Hne:y i≠1:=by
      have hv:y σ=1:=by simp [y,sqNodes,H.minval]
      rw [←hv]
      exact H.inj.ne his
    exact lt_of_le_of_ne Hle Hne

#print axioms residual_affine_root
end
end WangMomentSharp
