module
public import ClarisseEnvelopeSmall

@[expose] public section
open Finset Matrix Set
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1700000
variable {I:Type*}[Fintype I][DecidableEq I]

theorem star_tail_scalar {p q u v:ℝ}(hq:2/13<q)(hq1:q≤1)
    (hu:1≤u)(hv:1≤v)(hs:u^2+v^2+7≤p*(1-p)/q^2):
    2*u*v-u-v+1≤p/q:=by
  have qp:0<q:=by linarith
  have qq:0≤1-q:=by linarith
  have hlin:1-q≤(11/2)*q:=by linarith
  have hsq:(1-q)^2≤(121/4)*q^2:=by
    have hh:=mul_nonneg (sub_nonneg.mpr hlin) (show 0≤(11/2)*q+(1-q) by linarith)
    nlinarith only [hh]
  have hpp:p*(1-p-q)≤(1-q)^2/4:=by nlinarith [sq_nonneg (2*p-(1-q))]
  have hfrac:p*(1-p)/q^2≤p/q+8:=by
    apply (div_le_iff₀ (sq_pos_of_pos qp)).2
    have e:(p/q+8)*q^2=p*q+8*q^2:=by field_simp [qp.ne']
    rw [e]
    nlinarith only [hpp,hsq,sq_nonneg q]
  nlinarith only [hs,hfrac,sq_nonneg (u-v),hu,hv]

theorem azim_envelope {a:I→ℝ}{q:ℝ}(z:I→ℝ)(hz:∀i,(z i)^2≤1)
    (hcap:∀i j,i≠j→a i*a j*(z i*z j)≤q-a i*a j):
    blochEnvelope a q:=by
  let C:ℝ:=(Fintype.card (I→Fin 4):ℝ)⁻¹
  have p:0<C:=inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  let w (_:I→Fin 4):ℝ:=C
  let n (θ:I→Fin 4)(i:I):Fin 3→ℝ:=azim (z i) (θ i)
  have ww:∑θ,w θ=1:=by
    simpa [w,C,avg4,mul_sum] using avg4_const (I:=I) (1:ℝ)
  apply envelope_of_fintype w n (fun _=>p.le) ww (fun θ i=>azim_unit _ (hz i) _)
  intro i j hne
  have e:(∑θ,w θ*dot3 (n θ i) (n θ j))=z i*z j:=by
    change (∑θ:I→Fin 4,C*dot3 (azim (z i) (θ i)) (azim (z j) (θ j)))=_
    rw [←mul_sum]
    exact azim_avg_dot hne (z i) (z j)
  rw [e]
  exact hcap i j hne

theorem large_active_envelope {a:I→ℝ}{q:ℝ}(ha:∀i,0<a i)(hm:∑i,(a i)^2=1)
    (hq:2/13<q)
    (hc:letI:Fintype (Active a q):=Fintype.ofFinite _
        10≤Fintype.card (Active a q)):
    blochEnvelope a q:=by
  classical
  letI:Fintype (Active a q):=Fintype.ofFinite _
  have qp:0<q:=by linarith
  let s:Finset I:=univ.filter (isActive a q)
  have smem(i:I):i∈s↔isActive a q i:=by simp [s]
  have sc:10≤s.card:=by
    rw [←Fintype.card_subtype (isActive a q)]
    exact hc
  have hn:s.Nonempty:=card_pos.mp (by omega)
  obtain ⟨i0,hi0⟩:=hn
  letI:Nonempty I:=⟨i0⟩
  obtain ⟨top,_,htop⟩:=exists_max_image univ a (univ_nonempty)
  have a1(i:I):a i≤1:=by
    have e:(a i)^2≤∑j,(a j)^2:=single_le_sum (fun _ _=>sq_nonneg _) (mem_univ i)
    rw [hm] at e
    exact le_of_sq_le_sq (by simpa using e) (by norm_num)
  have q1:q≤1:=by
    obtain ⟨j,hij,e⟩:=(smem i0).mp hi0
    have h:a i0*a j≤1:=by
      have hh:=mul_le_mul (a1 i0) (a1 j) (ha j).le (by norm_num:0≤(1:ℝ))
      simpa using hh
    exact (e.trans_le h).le
  let p:ℝ:=(a top)^2
  let u(i:I):ℝ:=a top*a i/q
  have up(i:I):0<u i:=by unfold u;have h1:=ha top;have h2:=ha i;positivity
  have tail {i:I}(hi:isActive a q i)(hne:i≠top):1<u i:=by
    obtain ⟨j,_,hh⟩:=hi
    have e:a i*a j≤a i*a top:=mul_le_mul_of_nonneg_left (htop j (mem_univ _)) (ha i).le
    unfold u
    apply (lt_div_iff₀ qp).2
    nlinarith only [hh,e]
  have topActive:isActive a q top:=by
    by_cases h:i0=top
    · rw [h] at hi0
      exact (smem top).1 hi0
    refine ⟨i0,Ne.symm h,?_⟩
    have tu:=tail ((smem i0).mp hi0) h
    have hh:1<a top*a i0/q:=tu
    simpa using (lt_div_iff₀ qp).1 hh
  have topMem:top∈s:=(smem top).mpr topActive
  let z(i:I):ℝ:=if i=top then 1 else if isActive a q i then 1/u i-1 else 0
  have zsq(i:I):(z i)^2≤1:=by
    by_cases h:i=top
    · simp [z,h]
    by_cases hi:isActive a q i
    · have ut:=tail hi h
      have h1:1/u i≤1:=(div_le_one (up i)).2 ut.le
      have h0:0≤1/u i:=by positivity
      rw [show z i=1/u i-1 by simp [z,h,hi]]
      nlinarith [mul_nonneg h0 (show 0≤2-1/u i by linarith)]
    · simp [z,h,hi]
  have pairTop {i:I}(hi:isActive a q i)(hne:i≠top):
      a top*a i*(z top*z i)=q-a top*a i:=by
    have hu:0<u i:=up i
    have e:a top*a i*(1/u i)=q:=by
      unfold u
      field_simp [qp.ne',(ha top).ne',(ha i).ne']
    rw [show z top=1 by simp [z],show z i=1/u i-1 by simp [z,hne,hi],one_mul]
    nlinarith only [e]
  have tailMass {i j:I}(hi:isActive a q i)(hj:isActive a q j)
      (hitop:i≠top)(hjtop:j≠top)(hne:i≠j):
      (u i)^2+(u j)^2+7≤p*(1-p)/q^2:=by
    let t:=s.erase top
    let r:=(t.erase i).erase j
    have hiT:i∈t:=mem_erase.mpr ⟨hitop,(smem i).2 hi⟩
    have hjT:j∈t:=mem_erase.mpr ⟨hjtop,(smem j).2 hj⟩
    have hjT':j∈t.erase i:=mem_erase.mpr ⟨Ne.symm hne,hjT⟩
    have rc:7≤r.card:=by
      dsimp [r,t] at *
      rw [card_erase_of_mem hjT',card_erase_of_mem hiT,card_erase_of_mem topMem]
      omega
    have hr:∀k∈r,1≤(u k)^2:=by
      intro k hk
      have ht:k∈t:=mem_of_mem_erase (mem_of_mem_erase hk)
      have eu:=tail ((smem k).1 (mem_of_mem_erase ht)) (mem_erase.mp ht).1
      nlinarith [mul_nonneg (sub_nonneg.mpr eu.le) (show 0≤u k+1 by linarith)]
    have lower:7≤∑k∈r,(u k)^2:=by
      calc
        _≤(r.card:ℝ):=by exact_mod_cast rc
        _=∑_k∈r,(1:ℝ):=by simp
        _≤_:=sum_le_sum hr
    have e1:(∑k∈r,(u k)^2)+(u j)^2=∑k∈t.erase i,(u k)^2:=sum_erase_add _ _ hjT'
    have e2:(∑k∈t.erase i,(u k)^2)+(u i)^2=∑k∈t,(u k)^2:=sum_erase_add _ _ hiT
    have subT:t⊆univ.erase top:=by intro k hk;exact mem_erase.mpr ⟨(mem_erase.mp hk).1,mem_univ _⟩
    have upper:(∑k∈t,(u k)^2)≤∑k∈univ.erase top,(u k)^2:=
      sum_le_sum_of_subset_of_nonneg subT (fun _ _ _=>sq_nonneg _)
    have e3:(∑k∈univ.erase top,(a k)^2)+p=1:=by
      have e:=sum_erase_add (univ:Finset I) (fun k=>(a k)^2) (mem_univ top)
      rw [hm] at e
      exact e
    have e4:(∑k∈univ.erase top,(u k)^2)=p*(1-p)/q^2:=by
      have he(k:I):(u k)^2=(p/q^2)*(a k)^2:=by
        dsimp [u,p];rw [div_pow,mul_pow];ring
      simp_rw [he]
      rw [←mul_sum,show (∑k∈univ.erase top,(a k)^2)=1-p by linarith only [e3]]
      ring
    rw [e4] at upper
    linarith
  have tailCap {i j:I}(hi:isActive a q i)(hj:isActive a q j)
      (hitop:i≠top)(hjtop:j≠top)(hne:i≠j):
      a i*a j*(z i*z j)≤q-a i*a j:=by
    have hs:=tailMass hi hj hitop hjtop hne
    have bd:=star_tail_scalar hq q1 (tail hi hitop).le (tail hj hjtop).le hs
    have pp:0<p:=sq_pos_of_pos (ha top)
    have coeff:0≤q^2/p:=by positivity
    have hh:=mul_le_mul_of_nonneg_left bd coeff
    have er:q^2/p*(p/q)=q:=by field_simp [qp.ne',pp.ne']
    rw [er] at hh
    have el:a i*a j*((1/u i-1)*(1/u j-1)+1)=
        q^2/p*(2*u i*u j-u i-u j+1):=by
      dsimp [u,p]
      field_simp [qp.ne',(ha top).ne',(ha i).ne',(ha j).ne']
      ring
    rw [←el] at hh
    rw [show z i=1/u i-1 by simp [z,hitop,hi],show z j=1/u j-1 by simp [z,hjtop,hj]]
    nlinarith only [hh]
  apply azim_envelope z zsq
  intro i j hne
  by_cases hi:isActive a q i <;> by_cases hj:isActive a q j
  · by_cases hitop:i=top
    · subst i
      exact (pairTop hj (Ne.symm hne)).le
    by_cases hjtop:j=top
    · subst j
      simpa [mul_comm,mul_left_comm,mul_assoc] using (pairTop hi hitop).le
    · exact tailCap hi hj hitop hjtop hne
  · have jn:j≠top:=fun e=>hj (e.symm ▸ topActive)
    simp [z,jn,hj]
    simpa [mul_comm] using inactive_cap hj (Ne.symm hne)
  · have in_:i≠top:=fun e=>hi (e.symm ▸ topActive)
    simp [z,in_,hi]
    exact inactive_cap hi hne
  · have in_:i≠top:=fun e=>hi (e.symm ▸ topActive)
    simp [z,in_,hi]
    exact inactive_cap hi hne

theorem root_blochEnvelope {a:I→ℝ}{alpha:ℝ}(ha:∀i,0<a i)(hm:∑i,(a i)^2=1)
    (h1:1<alpha)(h14:alpha<14)(hf:alphaF alpha (fun i=>a i^2)=1):
    blochEnvelope a (2/(14-alpha)):=by
  classical
  letI:Fintype (Active a (2/(14-alpha))):=Fintype.ofFinite _
  by_cases h:Fintype.card (Active a (2/(14-alpha)))≤9
  · exact small_active_envelope ha hm h1 h14 hf h
  have hq:(2/13:ℝ)<2/(14-alpha):=(lt_div_iff₀ (by linarith :0<14-alpha)).2 (by linarith)
  exact large_active_envelope ha hm hq (by omega)

#print axioms root_blochEnvelope
end
end ClarisseK2

