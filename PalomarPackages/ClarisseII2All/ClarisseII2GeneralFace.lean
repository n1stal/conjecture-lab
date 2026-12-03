module
public import ClarisseII2Face

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev Vec(J:Type*):=J×J→ℂ
abbrev SqMat(J:Type*):=Matrix J J ℂ
variable {J:Type*}[Fintype J][DecidableEq J]

def vecTrace(z:Vec J):ℂ:=∑i:J,z (i,i)
def pairGap(z:Vec J)(i j:J):ℝ:=(z (i,i)*conj (z (j,j))).re-normSq (z (i,j))
def alternatingMoment(z:Vec J)(i j h l:J):ℝ:=
  pairGap z i j+pairGap z h l-pairGap z i h-pairGap z j l

/-- Exact projection equality for the trace/Schmidt-rank inequality,
any finite complex square dimension and positive k. -/
theorem saturated_projection (k:ℕ)(hk:0<k){z:Vec J}(hr:rankK k z)(hz:z≠0)
    (heq:normSq (vecTrace z)=(k:ℝ)*mass z):
    ∃c:ℂ,∃P:SqMat J,P.IsHermitian∧P*P=P∧P.trace=(k:ℂ)∧
      ∀ij:J×J,z ij=c*P ij.1 ij.2:=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hkC:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  obtain ⟨a,b,hab⟩:=hr
  obtain ⟨u,v,hu,hn,ho,_⟩:=orthogonal_prod_decomp k a b
  have ze:z=∑i,prodVec (u i) (v i):=hab.trans hu
  let p:Vec J:=∑i:Fin k,prodVec (u i) (fun j=>conj (u i j))
  have un(i:Fin k):mass (u i)≤1:=by
    rcases hn i with h|h
    · rw [linf_mass] at h
      exact (by exact_mod_cast h :mass (u i)=1).le
    · simp [h.1,mass]
  have mconj(i:Fin k):mass (fun j=>conj (u i j))=mass (u i):=by
    simp [mass,Complex.normSq_conj]
  have pm:mass p=∑i:Fin k,mass (u i):=by
    unfold p
    rw [mass_orthogonal_sum k u (fun i j=>conj (u i j))]
    · apply sum_congr rfl;intro i _;exact mconj i
    · intro i
      rcases hn i with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h.1,by ext j;simp [h.1]⟩
    · exact ho
  have pbound:mass p≤(k:ℝ):=by
    rw [pm]
    have h:=sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin k)))=>un i)
    simpa using h
  have tr:vecTrace z=∑i:Fin k,∑j:J,u i j*v i j:=by
    unfold vecTrace
    rw [ze]
    simp only [Finset.sum_apply,prodVec]
    rw [sum_comm]
  have pz:linf p z=vecTrace z:=by
    rw [tr,ze]
    unfold p
    rw [linf_sum_left]
    apply sum_congr rfl
    intro i _
    rw [linf_sum_right]
    simp_rw [linf_tensor]
    rw [sum_eq_single i]
    · rcases hn i with h|h
      · rw [h,one_mul]
        simp [linf,dotProduct,Pi.star_apply,Complex.star_def]
      · simp [h.1,h.2,linf_zero_left]
    · intro j _ hne
      rw [ho i j hne.symm,zero_mul]
    · simp
  have zp:linf z p=conj (vecTrace z):=by rw [←linf_conj,pz]
  let c:ℂ:=vecTrace z/(k:ℂ)
  have cz:linf z (c •p)=(mass z:ℂ):=by
    rw [linf_smul,zp]
    unfold c
    rw [div_mul_eq_mul_div,Complex.mul_conj,heq]
    push_cast
    field_simp [hkC]
  have pcz:linf (c •p) z=(mass z:ℂ):=by rw [←linf_conj,cz,Complex.conj_ofReal]
  have mc:normSq c=mass z/(k:ℝ):=by
    unfold c
    rw [Complex.normSq_div,heq]
    have hnk:normSq (k:ℂ)=(k:ℝ)^2:=by simp [Complex.normSq_apply,pow_two]
    rw [hnk]
    field_simp [hkR.ne']
  have mcp:mass (c •p)=normSq c*mass p:=by
    simp only [mass,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]
  have subeq:mass (z-c •p)=mass z*(mass p-(k:ℝ))/(k:ℝ):=by
    have h:linf (z-c •p) (z-c •p)=
       linf z z-linf z (c •p)-linf (c •p) z+linf (c •p) (c •p):=by
      simp only [linf,dotProduct_sub,sub_dotProduct,Pi.star_apply,Pi.sub_apply,map_sub]
      rw [show star (z-c •p)=star z-star (c •p) by ext i;simp]
      rw [sub_dotProduct,sub_dotProduct]
      ring
    simp only [linf_mass,cz,pcz,mcp,mc] at h
    have r:=congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.add_re,Complex.sub_re] at r
    rw [r]
    field_simp [hkR.ne']
    ring
  have zm:0<mass z:=mass_pos hz
  have sn:mass (z-c •p)≤0:=by
    rw [subeq]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zm.le (sub_nonpos.mpr pbound)) hkR.le
  have sz:mass (z-c •p)=0:=le_antisymm sn (mass_nonneg _)
  have pc:z=c •p:=by
    apply sub_eq_zero.mp
    by_contra h
    linarith [mass_pos h]
  have pmk:mass p=(k:ℝ):=by
    rw [subeq] at sz
    have h:mass z*(mass p-(k:ℝ))=0:=by
      exact (div_eq_zero_iff.mp sz).resolve_right hkR.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left zm.ne')
  have allmass(i:Fin k):mass (u i)=1:=by
    have H:(∑i:Fin k,(1-mass (u i)))=0:=by
      rw [sum_sub_distrib,←pm,pmk]
      simp
    have Z:=sum_eq_zero_iff_of_nonneg (fun i (_:i∈(univ:Finset (Fin k)))=>sub_nonneg.mpr (un i)) |>.mp H i (mem_univ i)
    linarith
  let U:Matrix J (Fin k) ℂ:=fun j i=>u i j
  have U1:Uᴴ*U=1:=by
    ext i j
    change linf (u i) (u j)=(1:Matrix (Fin k) (Fin k) ℂ) i j
    by_cases h:i=j
    · subst j;rw [linf_mass,allmass];simp
    · rw [ho i j h,Matrix.one_apply_ne h]
  let P:SqMat J:=U*Uᴴ
  have Pherm:P.IsHermitian:=by
    change (U*Uᴴ)ᴴ=U*Uᴴ
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have Pid:P*P=P:=by
    unfold P
    calc
      _=U*(Uᴴ*U)*Uᴴ:=by simp [Matrix.mul_assoc]
      _=_:=by rw [U1,Matrix.mul_one]
  have Ptrace:P.trace=(k:ℂ):=by
    unfold P
    rw [Matrix.trace_mul_comm,U1,Matrix.trace_one]
    simp
  refine ⟨c,P,Pherm,Pid,Ptrace,?_⟩
  intro ij
  rcases ij with ⟨i,j⟩
  have pe:p (i,j)=P i j:=by
    change (∑s:Fin k,prodVec (u s) (fun l=>conj (u s l))) (i,j)=(U*Uᴴ) i j
    rw [Matrix.mul_apply]
    simp only [Finset.sum_apply,prodVec]
    apply sum_congr rfl
    intro s _
    rfl
  rw [pc,Pi.smul_apply,smul_eq_mul,pe]

/-- A rank-k projection in dimension k+1 has rank-one complement. -/
theorem complementary_rank_one(k:ℕ)(hd:Fintype.card J=k+1)
    (P:SqMat J)(hh:P.IsHermitian)(hid:P*P=P)(ht:P.trace=(k:ℂ)):
    ∃u:J→ℂ,(1:SqMat J)-P=SongChen.outer u:=by
  let Q:SqMat J:=1-P
  have Qherm:Qᴴ=Q:=by unfold Q;rw [conjTranspose_sub,conjTranspose_one,hh]
  have Qid:Q*Q=Q:=by unfold Q;noncomm_ring [hid]
  have Qpos:Q.PosSemidef:=by
    have h:=Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [Qherm,Qid] at h
  have Qt:Q.trace=1:=by unfold Q;rw [trace_sub,trace_one,ht,hd];push_cast;ring
  exact SongChen.psd_rankone_of_eq Q Qpos (by rw [Qid,Qt];norm_num)

/-- Alternating moment rigidity at the actual exposed SN_k face,
for arbitrary finite dimension k+1 and distinct pairs. -/
theorem saturated_alternating_moment(k:ℕ)(hk:0<k)(hd:Fintype.card J=k+1)
    {z:Vec J}(hr:rankK k z)
    (heq:normSq (vecTrace z)=(k:ℝ)*mass z)
    (i j h l:J)(hij:i≠j)(hhl:h≠l)(hih:i≠h)(hjl:j≠l):
    alternatingMoment z i j h l=0:=by
  by_cases hz:z=0
  · simp [hz,alternatingMoment,pairGap]
  obtain ⟨c,P,hh,hid,ht,hzP⟩:=saturated_projection k hk hr hz heq
  obtain ⟨u,hu⟩:=complementary_rank_one k hd P hh hid ht
  have dg(i: J):P i i=(1-(normSq (u i):ℂ)):=by
    have h:=congrArg (fun M:SqMat J=>M i i) hu
    simp only [Matrix.sub_apply,Matrix.one_apply_eq,SongChen.outer_apply,Complex.mul_conj] at h
    exact (sub_eq_iff_eq_add.mp h).symm ▸ by ring
  have fg(i j:J)(hne:i≠j):P i j=-(u i*conj (u j)):=by
    have h:=congrArg (fun M:SqMat J=>M i j) hu
    simp [Matrix.sub_apply,Matrix.one_apply_ne hne,SongChen.outer_apply] at h
    linear_combination -h
  have pg(i j:J)(hne:i≠j):pairGap z i j=
      normSq c*(1-normSq (u i)-normSq (u j)):=by
    unfold pairGap
    rw [hzP (i,i),hzP (j,j),hzP (i,j),dg i,dg j,fg i j hne]
    rw [map_mul,map_sub,map_one,Complex.conj_ofReal]
    rw [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_conj]
    have e:c*(1-(normSq (u i):ℂ))*(conj c*(1-(normSq (u j):ℂ)))=
       (c*conj c)*((1-(normSq (u i):ℂ))*(1-(normSq (u j):ℂ))):=by ring
    rw [e,Complex.mul_conj]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  unfold alternatingMoment
  rw [pg i j hij,pg h l hhl,pg i h hih,pg j l hjl]
  ring

#print axioms saturated_projection
#print axioms saturated_alternating_moment
end
end ClarisseII2All
