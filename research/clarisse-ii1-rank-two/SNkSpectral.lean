module
public import SNkGammaRoot
public import SNkScalarTransform
public import SNkClipping

@[expose] public section
open Finset Set
open scoped BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 750000
variable {K:Type*}[Fintype K][DecidableEq K]

def spectralGammaCondition(k:ℕ)(l:K→ℝ):Prop:=
  (∑i,l i)=1∧∀f:K→ℝ,(∑i,(f i-1)^2)≤1→gamma k univ (fun i=>l i*f i)
theorem spectrum_gamma {k:ℕ}{l:K→ℝ}(h:spectralGammaCondition k l):gamma k univ l:=by
  simpa only [mul_one] using h.2 (fun _=>1) (by simp)

theorem elementary_congr {s:Finset K}{l l':K→ℝ}(h:∀i∈s,l i=l' i)(j:ℕ):
    elementary s l j=elementary s l' j:=by
  unfold elementary
  apply sum_congr rfl;intro t ht
  apply prod_congr rfl;intro i hi
  exact h i ((mem_powersetCard.mp ht).1 hi)
theorem gamma_congr {k:ℕ}{s:Finset K}{l l':K→ℝ}(h:∀i∈s,l i=l' i):
    gamma k s l↔gamma k s l':=by
  unfold gamma
  simp_rw [elementary_congr h]
theorem gamma_delete_set {s u:Finset K}{k:ℕ}{l:K→ℝ}
    (hus:u⊆s)(hu:u.card≤k)(hk:k≤s.card)(h:gamma k s l):
    gamma (k-u.card) (s\u) l:=by
  induction u using Finset.induction_on generalizing s k with
  | empty=>simpa using h
  | insert p u hp ih=>
    have ps:p∈s:=hus (mem_insert_self _ _)
    have us:u⊆s.erase p:=by
      intro i hi
      exact mem_erase.mpr ⟨by intro e;subst i;exact hp hi,hus (mem_insert_of_mem hi)⟩
    rw [card_insert_of_notMem hp] at hu ⊢
    have hd:=gamma_delete (by omega :1≤k) hk ps h
    have e:=ih us (by omega) (by rw [card_erase_of_mem ps];omega) hd
    have eq:(s.erase p)\u=s\insert p u:=by ext i;simp [and_assoc,and_left_comm,and_comm,not_or]
    rw [eq,show k-1-u.card=k-(u.card+1) by omega] at e
    exact e
theorem zero_slot_gamma {k:ℕ}{l:K→ℝ}(h:spectralGammaCondition k l)(p:K):
    gamma k (univ.erase p) l:=by
  let f(i:K):ℝ:=if i=p then 0 else 1
  have dev:(∑i,(f i-1)^2)=1:=by
    rw [SchmidtTwo.split_sum p (fun i=>(f i-1)^2)]
    have he:(∑i∈univ.erase p,(f i-1)^2)=0:=by
      apply sum_eq_zero;intro i hi
      simp only [f,ite_eq_right (mem_erase.mp hi).1,sub_self,zero_pow (by decide:2≠0)]
    rw [he,add_zero];norm_num [f]
  have e:=h.2 f dev.le
  have e0:l p*f p=0:=by simp [f]
  have g:gamma k (univ.erase p) (fun i=>l i*f i):=(gamma_zero_erase (mem_univ p) e0).mp e
  exact (gamma_congr (fun i hi=>by simp [f,(mem_erase.mp hi).1])).mp g

/-- All-k scalar conclusion under the actual elementary-symmetric
radius-one tests. The physical determinant bridge proves these tests
for every k-block-positive witness. -/
theorem gamma_spectral_radius (k:ℕ)(l y:K→ℝ)(hk:3≤k)(hD:k<Fintype.card K)
    (h:spectralGammaCondition k l)(hy:∀i,0≤y i)
    (hn:(∑i,(y i-1)^2)≤(k:ℝ)):
    0≤∑i,l i*y i:=by
  by_contra! neg
  have kp:0<(k:ℝ):=by exact_mod_cast (by omega:0<k)
  obtain ⟨t,tp,ht,hs,hneg,hmax,dist⟩:=closest_clip_data l y h.1 hy neg k kp hn
  let F:=freeSet l t
  let M:=clipSet l t
  let T:ℝ:=∑i∈F,l i
  let S:ℝ:=∑i∈F,l i^2
  change 0<T at ht
  change 0<S at hs
  change ∃i∈F,l i<0 at hneg
  change ∀i∈F,l i*T≤S at hmax
  change (M.card:ℝ)+T^2/S<k at dist
  have mlt:M.card<k:=by
    have mm:(M.card:ℝ)<k:=by linarith [div_nonneg (sq_nonneg T) hs.le]
    exact_mod_cast mm
  by_cases mz:M.card=0
  · have Me:M=∅:=card_eq_zero.mp mz
    have Fe:F=(Finset.univ:Finset K):=by
      change freeSet l t=(Finset.univ:Finset K)
      rw [←clip_free_complement l t,show clipSet l t=M from rfl,Me]
      ext i;simp
    have T1:T=1:=by unfold T;rw [Fe];exact h.1
    have SS:S=∑i,l i^2:=by unfold S;rw [Fe]
    have hL:S⁻¹<(k:ℝ):=by
      rw [mz,T1] at dist
      simpa [one_div] using dist
    have g:=spectrum_gamma h
    have ng:∃i∈(univ:Finset K),l i<0:=by simpa [Fe] using hneg
    have gT:T=∑i∈(univ:Finset K),l i:=by unfold T;rw [Fe]
    have gS:S=∑i∈(univ:Finset K),l i^2:=SS
    have hm:∀i∈(univ:Finset K),l i*T≤S:=by simpa [Fe] using hmax
    have lb:=gamma_effective_rank (by omega:2≤k) (by simpa using hD.le) g ng T S gT gS ht hs hm
    rw [T1,one_pow,one_div] at lb
    have S2:S≤1/2:=by
      have k2:2≤(k:ℝ)-1:=by
        have e:(3:ℝ)≤k:=by exact_mod_cast hk
        linarith
      have e:2≤S⁻¹:=k2.trans lb
      have e2:=mul_le_mul_of_nonneg_right e hs.le
      rw [inv_mul_cancel₀ hs.ne'] at e2
      linarith
    letI : Nonempty K:=Fintype.card_pos_iff.mp (by omega)
    obtain ⟨p,_,mp⟩:=exists_max_image (univ:Finset K) l univ_nonempty
    have maxp:∀i,l i≤l p:=fun i=>mp i (mem_univ i)
    have ap:0<l p:=by
      by_contra! ah
      have sum0:(∑i,l i)≤0:=sum_nonpos fun i _=>(maxp i).trans ah
      rw [h.1] at sum0
      linarith
    have aS:l p≤∑i,l i^2:=by
      have e:=hm p (mem_univ p)
      rw [T1,mul_one,SS] at e
      exact e
    have neg0:∃i,l i<0:=by simpa using ng
    obtain ⟨f,hf,negmu,wp,transform⟩:=unclipped_spectral_perturbation l p h.1 maxp ap aS (SS ▸ S2) neg0
    let μ(i:K):ℝ:=l i*f i
    let U:ℝ:=∑i,μ i
    let W:ℝ:=∑i,(μ i)^2
    change 0<W at wp
    change 0≤U→U^2≤((∑i,l i^2)⁻¹-1)*W∧∀i,μ i*U≤W at transform
    have gm:gamma k univ μ:=h.2 f hf.le
    have Un:0≤U:=by
      have e:=gm 1 (by omega)
      rw [elementary_one] at e
      exact e
    have Up:0<U:=by
      have eq:=elementary_two univ μ
      have en:=gm 2 (by omega)
      change 2*elementary univ μ 2=U^2-W at eq
      by_contra! non
      have uz:U=0:=le_antisymm non Un
      rw [uz,zero_pow (by decide:2≠0)] at eq
      linarith
    obtain ⟨upper,umax⟩:=transform Un
    have mneg:∃i∈(univ:Finset K),μ i<0:=by simpa [μ] using negmu
    have lb2:=gamma_effective_rank (by omega:2≤k) (by simpa using hD.le) gm mneg U W rfl rfl Up wp
      (fun i _=>umax i)
    have upper2:U^2/W≤S⁻¹-1:=by
      apply (div_le_iff₀ wp).mpr
      rw [SS]
      exact upper
    linarith
  · obtain ⟨p,hp⟩:=card_pos.mp (Nat.pos_of_ne_zero mz)
    let s:Finset K:=univ.erase p
    let u:Finset K:=M.erase p
    have uc:u.card=M.card-1:=card_erase_of_mem hp
    have us:u⊆s:=by
      intro i hi
      exact mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ _⟩
    have sk:k≤s.card:=by
      unfold s
      rw [card_erase_of_mem (mem_univ p),card_univ]
      omega
    have gs:gamma k s l:=zero_slot_gamma h p
    have gc:=gamma_delete_set us (by omega:u.card≤k) sk gs
    have eq:s\u=F:=by
      change (univ.erase p)\(M.erase p)=freeSet l t
      rw [←clip_free_complement l t,show clipSet l t=M from rfl]
      ext i
      by_cases e:i=p
      · subst i;simp [hp]
      · simp [e]
    rw [eq] at gc
    have level:2≤k-u.card:=by omega
    have lc:k-u.card≤F.card:=by
      rw [←eq,card_sdiff_of_subset us]
      omega
    have lb:=gamma_effective_rank level lc gc hneg T S rfl rfl ht hs hmax
    have cast:((k-u.card:ℕ):ℝ)-1=(k:ℝ)-(M.card:ℝ):=by
      rw [Nat.cast_sub (by omega:u.card≤k),uc,Nat.cast_sub (by omega:1≤M.card)]
      ring
    rw [cast] at lb
    linarith
#print axioms gamma_spectral_radius
end
end SchmidtTwo
