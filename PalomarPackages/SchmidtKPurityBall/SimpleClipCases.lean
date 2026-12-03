module
public import TwoClipCases

@[expose] public section
open Finset SchmidtTwo SchmidtK
open scoped BigOperators
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1300000
variable {K:Type*}[Fintype K][DecidableEq K]

def simpleClipConstant(k:ℕ):ℝ:=
  6+2*defectConstant k+noClipTopConstant k+2*noClipNormConstant k+
    4*defectConstant k*noClipTailConstant k
theorem clipConstant_ge_five(k:ℕ):5≤simpleClipConstant k:=by
  unfold simpleClipConstant
  have a:=defectConstant_nonneg k
  have b:0≤noClipTopConstant k:=by unfold noClipTopConstant;positivity
  have c:0≤noClipNormConstant k:=by unfold noClipNormConstant;positivity
  have d:0≤noClipTailConstant k:=by unfold noClipTailConstant;positivity
  nlinarith only [a,b,c,d,mul_nonneg a d]
theorem clipConstant_ge_defect(k:ℕ):2*defectConstant k≤simpleClipConstant k:=by
  unfold simpleClipConstant
  have a:=defectConstant_nonneg k
  have b:0≤noClipTopConstant k:=by unfold noClipTopConstant;positivity
  have c:0≤noClipNormConstant k:=by unfold noClipNormConstant;positivity
  have d:0≤noClipTailConstant k:=by unfold noClipTailConstant;positivity
  nlinarith only [a,b,c,d,mul_nonneg a d]
theorem clipConstant_ge_tail(k:ℕ):
    noClipTopConstant k+2*noClipNormConstant k+4*defectConstant k*noClipTailConstant k≤simpleClipConstant k:=by
  unfold simpleClipConstant
  linarith only [defectConstant_nonneg k]
theorem tailConstant_ge_one(k:ℕ):1≤noClipTailConstant k:=by
  unfold noClipTailConstant
  have q:0≤8*((k:ℝ)+1)^3:=by positivity
  linarith

theorem defectConstant_mono {i j:ℕ}(h:i≤j):defectConstant i≤defectConstant j:=by
  unfold defectConstant
  have e:(i:ℝ)≤j:=by exact_mod_cast h
  gcongr

/-- Genuine no-clip stratum from the exact optimized spectral gap, followed
by finite-list concentration after deletion of the largest slot. -/
theorem gamma_no_clip_near_ones [Nonempty K]{k:ℕ}(hk:3≤k)
    (hd:k<Fintype.card K)(l:K→ℝ)(hg:spectralGammaCondition k l)
    (t:ℝ)(tp:0<t)(ts:clipScore l t=0)(hn:∃i,l i<0)
    (e:ℝ)(he:0≤e)(he1:e≤1/2)
    (hDlo:(k:ℝ)≤∑i,(clip t (l i)-1)^2)
    (hDhi:∑i,(clip t (l i)-1)^2≤(k:ℝ)+e)
    (h0:(clipSet l t).card=0)
    (hsmall:noClipTailConstant k*e+8*defectConstant k*(noClipTailConstant k*e)<1):
    ∃w:Finset K,w.card=k∧
      (∑i,(clip t (l i)-(if i∈w then 0 else 1))^2)≤simpleClipConstant k*e:=by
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
  change ∀i∈F,x i≤1 at xmax
  change (∑i,(clip t (l i)-1)^2)=(M.card:ℝ)+L at dist
  rw [dist] at hDlo hDhi
  have hM0:M.card=0:=h0
  have hm:M=∅:=card_eq_zero.mp hM0
  have hF:F=univ:=by
    unfold F
    rw [←clip_free_complement l t,show clipSet l t=M from rfl,hm]
    simp
  have T1:T=1:=by unfold T;rw [hF];exact hg.1
  have hS:S=∑i,l i^2:=by unfold S;rw [hF]
  have tEq:t=T/S:=by rw [eq,mul_div_cancel_right₀ _ Sp.ne']
  have t1:t=1/S:=by rw [tEq,T1]
  have Lv:L=S⁻¹:=by unfold L;rw [t1,one_div];field_simp [Sp.ne']
  rw [hM0,Nat.cast_zero,zero_add,Lv] at hDlo hDhi
  have S_half:S≤1/2:=by
    have h:=mul_le_mul_of_nonneg_right hDlo Sp.le
    rw [inv_mul_cancel₀ Sp.ne'] at h
    have k2:(2:ℝ)≤k:=by exact_mod_cast (by omega:2≤k)
    have i:=mul_le_mul_of_nonneg_right k2 Sp.le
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
  obtain ⟨Tp',Rp',negY,maxY,gY,Lsum,Lsq,Llo,Lhi,diff,top⟩:=
    no_clip_tail_estimates k (by omega) hd l p hg hmax' ap hn (hS ▸ aS)
      (hS ▸ S_half) e he (by linarith) (hS ▸ hDhi)
  let T':ℝ:=∑i∈univ.erase p,l i
  let R':ℝ:=∑i∈univ.erase p,l i^2
  let y(i:K):ℝ:=(T'/R')*l i
  let L':ℝ:=T'^2/R'
  change ∃i∈univ.erase p,y i<0 at negY
  change ∀i∈univ.erase p,y i≤1 at maxY
  change gamma k (univ.erase p) y at gY
  change L'=∑i∈univ.erase p,y i at Lsum
  change L'=∑i∈univ.erase p,y i^2 at Lsq
  change (k:ℝ)-1≤L' at Llo
  change L'≤(k:ℝ)-1+noClipTailConstant k*e at Lhi
  change (∑i∈univ.erase p,(l i/(∑j,l j^2)-y i)^2)≤noClipNormConstant k*e at diff
  change (l p/(∑j,l j^2)-1)^2≤noClipTopConstant k*e at top
  rw [←hS] at diff top
  have ec:0≤noClipTailConstant k*e:=
    mul_nonneg ((zero_le_one).trans (tailConstant_ge_one k)) he
  have ec1:noClipTailConstant k*e≤1:=by
    nlinarith only [hsmall,mul_nonneg (defectConstant_nonneg k) ec]
  have hFc:k≤(univ.erase p).card:=by rw [card_erase_of_mem (mem_univ p),card_univ];omega
  obtain ⟨w,wh,wc,hhot⟩:=gamma_near_ones hk hFc gY negY maxY L'
      (noClipTailConstant k*e) Lsum Lsq Llo Lhi ec ec1 hsmall
  let w':Finset K:=insert p w
  have wi:p∉w:=fun h=> (mem_erase.mp (wh h)).1 rfl
  have wc':w'.card=k:=by unfold w';rw [card_insert_of_notMem (show p∉w from wi),wc];omega
  have bound:=append_top_slot_bound (fun i=>l i/S) y p w wh
    (noClipNormConstant k*e) (noClipTopConstant k*e)
    (2*defectConstant k*(noClipTailConstant k*e)) diff top hhot
  have bw:(∑i,(x i-(if i∈w' then 1 else 0))^2)≤simpleClipConstant k*e:=by
    have eqx(i:K):x i=l i/S:=by unfold x;rw [t1,one_div,div_eq_mul_inv,mul_comm]
    simp_rw [eqx]
    unfold w'
    have h:=mul_le_mul_of_nonneg_right (clipConstant_ge_tail k) he
    nlinarith only [bound,h]
  have ww:w'⊆F:=by rw [hF];exact subset_univ _
  obtain ⟨cc,dd⟩:=clipped_indicator_identity l t w' ww
  refine ⟨M∪w',?_,?_⟩
  · rw [show (M∪w').card=M.card+w'.card from cc,hM0,wc',zero_add]
  · rw [show (∑i,(clip t (l i)-(if i∈M∪w' then 0 else 1))^2)=
        ∑i∈F,(x i-(if i∈w' then 1 else 0))^2 from dd,hF]
    exact bw

/-- Intermediate actual clipping: remove one slot at cost zero by the
unit-ball multiplier test, delete the other clipped slots, and use
the remaining Gamma_ell cone for ell>=3. -/
theorem gamma_middle_clip_near_ones {k:ℕ}(hk:3≤k)
    (hd:k<Fintype.card K)(l:K→ℝ)(hg:spectralGammaCondition k l)
    (t:ℝ)(tp:0<t)(ts:clipScore l t=0)(hn:∃i,l i<0)
    (e:ℝ)(he:0≤e)(he1:e≤1/2)
    (hDlo:(k:ℝ)≤∑i,(clip t (l i)-1)^2)
    (hDhi:∑i,(clip t (l i)-1)^2≤(k:ℝ)+e)
    (hm1:1≤(clipSet l t).card)(hm2:(clipSet l t).card≤k-2)
    (hsmall:noClipTailConstant k*e+8*defectConstant k*(noClipTailConstant k*e)<1):
    ∃w:Finset K,w.card=k∧
      (∑i,(clip t (l i)-(if i∈w then 0 else 1))^2)≤simpleClipConstant k*e:=by
  let M:=clipSet l t
  let F:=freeSet l t
  let S:=∑i∈F,l i^2
  let x(i:K):ℝ:=t*l i
  let L:=t^2*S
  obtain ⟨Tp,Sp,eq,hnegF,xmax,lsum,lsq,dist⟩:=normalized_clip_root_data l t tp ts hn
  change ∃i∈F,x i<0 at hnegF
  change ∀i∈F,x i≤1 at xmax
  change L=∑i∈F,x i at lsum
  change L=∑i∈F,x i^2 at lsq
  change (∑i,(clip t (l i)-1)^2)=(M.card:ℝ)+L at dist
  rw [dist] at hDlo hDhi
  have h1:1≤M.card:=hm1
  have h2:M.card≤k-2:=hm2
  obtain ⟨p,hp⟩:=Finset.card_pos.mp (by omega:0<M.card)
  have hF:Mᶜ=F:=clip_free_complement l t
  have z:=zero_slot_gamma hg p
  have sub:M.erase p⊆(univ:Finset K).erase p:=fun i hi=>
    mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ i⟩
  have hc:k≤((univ:Finset K).erase p).card:=by rw [card_erase_of_mem (mem_univ p),card_univ];omega
  have mcard:(M.erase p).card=M.card-1:=card_erase_of_mem hp
  have rest:=gamma_delete_set sub (by omega: (M.erase p).card≤k) hc z
  have eset:((univ:Finset K).erase p)\(M.erase p)=F:=by
    rw [←hF]
    ext i
    by_cases hi:i=p
    · subst i;simp [hp]
    · simp [hi]
  let j:=k-M.card+1
  have jc:3≤j:=by unfold j;omega
  have jk:j≤k:=by unfold j;omega
  have eqj:k-(M.erase p).card=j:=by rw [mcard];unfold j;omega
  rw [eqj,eset] at rest
  have gj:gamma j F x:=gamma_scale rest t tp.le
  have hFc:j≤F.card:=by
    rw [←hF,card_compl]
    unfold j
    omega
  have er:(j:ℝ)-1=(k:ℝ)-(M.card:ℝ):=by
    unfold j
    rw [Nat.cast_add,Nat.cast_sub (by omega:M.card≤k),Nat.cast_one]
    ring
  have Llo:(j:ℝ)-1≤L:=by rw [er];linarith
  have Lhi:L≤(j:ℝ)-1+e:=by rw [er];linarith
  have et:e≤noClipTailConstant k*e:=by
    have z:=mul_le_mul_of_nonneg_right (tailConstant_ge_one k) he
    simpa using z
  have dc:=defectConstant_mono jk
  have hsmall':e+8*defectConstant j*e<1:=by
    have z:=mul_le_mul dc et he (defectConstant_nonneg k)
    nlinarith only [hsmall,et,z]
  obtain ⟨w,wh,wc,hhot⟩:=gamma_near_ones jc hFc gj hnegF xmax L e lsum lsq
    Llo Lhi he (by linarith) hsmall'
  obtain ⟨cc,dd⟩:=clipped_indicator_identity l t w wh
  refine ⟨M∪w,?_,?_⟩
  · rw [show (M∪w).card=M.card+w.card from cc,wc]
    unfold j
    omega
  · rw [show (∑i,(clip t (l i)-(if i∈M∪w then 0 else 1))^2)=
        ∑i∈F,(x i-(if i∈w then 1 else 0))^2 from dd]
    have a:=mul_le_mul_of_nonneg_right dc he
    have b:=mul_le_mul_of_nonneg_right (clipConstant_ge_defect k) he
    nlinarith only [hhot,a,b]
end
end SchmidtCollar
#print axioms SchmidtCollar.gamma_no_clip_near_ones
#print axioms SchmidtCollar.gamma_middle_clip_near_ones
