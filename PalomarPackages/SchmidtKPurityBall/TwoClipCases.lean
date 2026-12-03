module
public import SpectralHoleCompression
public import PhysicalClipGeometry

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1100000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]

theorem clipped_indicator_identity(l:K→ℝ)(t:ℝ)(w:Finset K)(hw:w⊆freeSet l t):
    ((clipSet l t)∪w).card=(clipSet l t).card+w.card∧
    (∑i,(clip t (l i)-(if i∈(clipSet l t)∪w then 0 else 1))^2)=
      ∑i∈freeSet l t,(t*l i-(if i∈w then 1 else 0))^2:=by
  let M:=clipSet l t
  let F:=freeSet l t
  have eq:Mᶜ=F:=by
    ext i
    simp [M,F,clipSet,freeSet,not_le]
  have disj:Disjoint M w:=by
    apply Finset.disjoint_left.mpr
    intro i hi hiw
    have h:=hw hiw
    change i∈F at h
    rw [←eq] at h
    exact (mem_compl.mp h) hi
  refine ⟨card_union_of_disjoint disj,?_⟩
  change (∑i,(clip t (l i)-(if i∈M∪w then 0 else 1))^2)=_
  rw [←sum_add_sum_compl M,eq]
  have z:(∑i∈M,(clip t (l i)-(if i∈M∪w then 0 else 1))^2)=0:=by
    apply sum_eq_zero
    intro i hi
    rw [clipped_value l t hi]
    simp [hi]
  rw [z,zero_add]
  apply sum_congr rfl
  intro i hi
  have hn:i∉M:=by rw [←eq] at hi;exact mem_compl.mp hi
  rw [free_clip_value l t hi]
  by_cases hiw:i∈w <;> simp [hn,hiw]
  ring

def twoClipError(e:ℝ):ℝ:=687*e+4*relativeStabilityError (217*e)
theorem twoClipError_nonneg(e:ℝ)(he:0≤e):0≤twoClipError e:=by
  unfold twoClipError
  positivity [relativeStabilityError_nonneg (217*e) (by positivity)]

/-- All three clipping strata for k=2. Any exact clipped zero-score
spectrum near the verified radius-two lower bound is uniformly close
to a two-hole projection spectrum. -/
theorem twoBP_near_clipped_spectrum [Nonempty A][Nonempty B]
    (U:unitary (Mat A B))(l:A×B→ℝ)(hb:twoBP (specM U l))
    (hg:spectralGammaCondition 2 l)(hd:2<Fintype.card (A×B))
    (t:ℝ)(tp:0<t)(ts:clipScore l t=0)(hn:∃i,l i<0)
    (e:ℝ)(he:0≤e)(he1:e≤1/2)
    (hDlo:2≤∑i,(clip t (l i)-1)^2)(hDhi:∑i,(clip t (l i)-1)^2≤2+e)
    (hErr:relativeStabilityError (217*e)<1):
    ∃w:Finset (A×B),w.card=2∧
      (∑i,(clip t (l i)-(if i∈w then 0 else 1))^2)≤twoClipError e:=by
  let K:=A×B
  let M:=clipSet l t
  let F:=freeSet l t
  let T:=∑i∈F,l i
  let S:=∑i∈F,l i^2
  let x(i:K):ℝ:=t*l i
  let L:=t^2*S
  obtain ⟨Tp,Sp,eq,hnegF,xmax,lsum,lsq,dist⟩:=normalized_clip_root_data l t tp ts hn
  change 0<T at Tp
  change 0<S at Sp
  change T=t*S at eq
  change ∃i∈F,x i<0 at hnegF
  change ∀i∈F,x i≤1 at xmax
  change L=∑i∈F,x i at lsum
  change L=∑i∈F,x i^2 at lsq
  change (∑i,(clip t (l i)-1)^2)=(M.card:ℝ)+L at dist
  rw [dist] at hDlo hDhi
  have Lp:0<L:=by unfold L;positivity
  have hM:M.card≤2:=by
    by_contra! hh
    have m3:(3:ℝ)≤M.card:=by exact_mod_cast hh
    linarith
  have δ0:0≤217*e:=by positivity
  have err0:0≤relativeStabilityError (217*e):=relativeStabilityError_nonneg _ δ0
  have eBound:e≤twoClipError e:=by unfold twoClipError;linarith
  have eBound2:217*e+2*relativeStabilityError (217*e)≤twoClipError e:=by unfold twoClipError;linarith
  have tEq:t=T/S:=by rw [eq,mul_div_cancel_right₀ _ Sp.ne']
  have Lval:L=T^2/S:=by rw [eq];unfold L;field_simp [Sp.ne']
  have cases:M.card=0∨M.card=1∨M.card=2:=by omega
  rcases cases with h0|h1|h2
  · have hm:M=∅:=card_eq_zero.mp h0
    have hF:F=univ:=by
      unfold F
      rw [←clip_free_complement l t,show clipSet l t=M from rfl,hm]
      simp
    have T1:T=1:=by unfold T;rw [hF];exact hg.1
    have hS:S=∑i,l i^2:=by unfold S;rw [hF]
    have t1:t=1/S:=by rw [tEq,T1]
    have Lv:L=S⁻¹:=by rw [Lval,T1,one_pow,one_div]
    rw [h0,Nat.cast_zero,zero_add,Lv] at hDlo hDhi
    have S_half:S≤1/2:=by
      have h:=mul_le_mul_of_nonneg_right hDlo Sp.le
      rw [inv_mul_cancel₀ Sp.ne'] at h
      linarith
    obtain ⟨p,_,hmax⟩:=exists_max_image (univ:Finset K) l univ_nonempty
    have hmax':∀i,l i≤l p:=fun i=>hmax i (mem_univ i)
    have ap:0<l p:=by
      by_contra! no
      have sm:∑i,l i≤0:=sum_nonpos (fun i _=>(hmax' i).trans no)
      rw [hg.1] at sm
      linarith
    have aS:l p≤S:=by
      have h:=xmax p (hF.symm ▸ mem_univ p)
      change t*l p≤1 at h
      rw [t1,one_div,←div_eq_inv_mul] at h
      exact (div_le_one Sp).mp h
    obtain ⟨Tp',Rp',_,_,_,_,_,Llo,Lhi,diff,top⟩:=no_clip_tail_estimates 2 le_rfl hd l p hg
      hmax' ap hn (hS ▸ aS) (hS ▸ S_half) e he (by linarith) (hS ▸ hDhi)
    let T':ℝ:=∑i∈univ.erase p,l i
    let R':ℝ:=∑i∈univ.erase p,l i^2
    let y(i:K):ℝ:=(T'/R')*l i
    change 0<T' at Tp'
    change 0<R' at Rp'
    change (2:ℝ)-1≤T'^2/R' at Llo
    norm_num at Llo
    change T'^2/R'≤(2:ℝ)-1+noClipTailConstant 2*e at Lhi
    change (∑i∈univ.erase p,(l i/(∑j,l j^2)-y i)^2)≤noClipNormConstant 2*e at diff
    change (l p/(∑j,l j^2)-1)^2≤noClipTopConstant 2*e at top
    rw [←hS] at diff top
    rw [show noClipTailConstant 2=217 by norm_num [noClipTailConstant],show (2:ℝ)-1=1 by norm_num] at Lhi
    rw [show noClipNormConstant 2=72 by norm_num [noClipNormConstant]] at diff
    rw [show noClipTopConstant 2=108 by norm_num [noClipTopConstant]] at top
    obtain ⟨i,hi,hhot⟩:=relative_single_hole_one_hot U l hb p T' R' rfl rfl Tp' Rp'
      (217*e) δ0 Llo Lhi hErr
    let w:Finset K:={i}
    have wh:w⊆univ.erase p:=by simpa [w] using hi
    let w':Finset K:=insert p w
    have wi:p∉w:=fun h=> (mem_erase.mp (wh h)).1 rfl
    have wc:w'.card=2:=by unfold w' w;rw [card_insert_of_notMem (show p∉w from wi),card_singleton]
    have bound:=append_top_slot_bound (fun i=>l i/S) y p w wh
      (72*e) (108*e) (217*e+2*relativeStabilityError (217*e)) diff top
      (by simpa [w,y] using hhot)
    have bw:(∑i,(x i-(if i∈w' then 1 else 0))^2)≤twoClipError e:=by
      have eqx(i:K):x i=l i/S:=by unfold x;rw [t1,one_div,div_eq_mul_inv,mul_comm]
      simp_rw [eqx]
      unfold w' twoClipError
      linarith only [bound,he]
    have ww:w'⊆F:=by rw [hF];exact subset_univ _
    obtain ⟨cc,dd⟩:=clipped_indicator_identity l t w' ww
    refine ⟨M∪w',?_,?_⟩
    · change (M∪w').card=2
      rw [show (M∪w').card=M.card+w'.card from cc,h0,wc,zero_add]
    · rw [show (∑i,(clip t (l i)-(if i∈M∪w' then 0 else 1))^2)=
          ∑i∈F,(x i-(if i∈w' then 1 else 0))^2 from dd,hF]
      exact bw
  · obtain ⟨p,hp⟩:=card_eq_one.mp h1
    have hF:F=univ.erase p:=by
      unfold F
      rw [←clip_free_complement l t,show clipSet l t=M from rfl,hp]
      ext i
      simp [and_comm]
    rw [h1,Nat.cast_one] at hDlo hDhi
    have Llo:1≤T^2/S:=by rw [←Lval];linarith
    have Lhi:T^2/S≤1+217*e:=by rw [←Lval];linarith
    have hT':T=∑i∈univ.erase p,l i:=by unfold T;rw [hF]
    have hS':S=∑i∈univ.erase p,l i^2:=by unfold S;rw [hF]
    obtain ⟨i,hi,hhot⟩:=relative_single_hole_one_hot U l hb p T S hT' hS' Tp Sp
      (217*e) δ0 Llo Lhi hErr
    let w:Finset K:={i}
    have wsub:w⊆F:=by rw [hF];simpa [w] using hi
    obtain ⟨wc,de⟩:=clipped_indicator_identity l t w wsub
    refine ⟨M∪w,?_,?_⟩
    · rw [show (M∪w).card=M.card+w.card from wc,h1]
      simp [w]
    · rw [show (∑i,(clip t (l i)-(if i∈M∪w then 0 else 1))^2)=
          ∑i∈F,(t*l i-(if i∈w then 1 else 0))^2 from de,hF,tEq]
      apply le_trans _ eBound2
      simpa [w] using hhot
  · obtain ⟨cc,dd⟩:=clipped_indicator_identity l t ∅ (empty_subset F)
    refine ⟨M,by exact h2,?_⟩
    rw [show (∑i,(clip t (l i)-(if i∈M then 0 else 1))^2)=
          ∑i∈F,(x i)^2 by simpa [M,F,x] using dd,←lsq]
    rw [h2,Nat.cast_ofNat] at hDhi
    exact (by linarith:L≤e).trans eBound

end
end SchmidtCollar
#print axioms SchmidtCollar.twoBP_near_clipped_spectrum
