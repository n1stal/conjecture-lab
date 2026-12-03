module
public import ClarisseSharpness
public import RankOne

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK ClarisseK2
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseII2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev Vec:=Fin 4×Fin 4→ℂ
abbrev M4:=Matrix (Fin 4) (Fin 4) ℂ

def vecTrace(z:Vec):ℂ:=∑i:Fin 4,z (i,i)
def pairGap(z:Vec)(i j:Fin 4):ℝ:=(z (i,i)*conj (z (j,j))).re-normSq (z (i,j))
def alternatingMoment(z:Vec):ℝ:=pairGap z 0 1+pairGap z 2 3-pairGap z 0 2-pairGap z 1 3

theorem trace_bound(z:Vec)(h:rankK 3 z):normSq (vecTrace z)≤3*mass z:=by
  simpa [vecTrace] using trace_rankK_bound 3 z h

/-- Saturated trace/rank inequality: a nonzero coefficient matrix with
Schmidt rank ≤3 and equality is a scalar multiple of an actual rank-three
orthogonal projection. No condition on its phases or diagonal is imposed. -/
theorem saturated_projection {z:Vec}(hr:rankK 3 z)(hz:z≠0)
    (heq:normSq (vecTrace z)=3*mass z):
    ∃c:ℂ,∃P:M4,P.IsHermitian∧P*P=P∧P.trace=3∧
      ∀ij:Fin 4×Fin 4,z ij=c*P ij.1 ij.2:=by
  obtain ⟨a,b,hab⟩:=hr
  obtain ⟨u,v,hu,hn,ho,_⟩:=orthogonal_prod_decomp 3 a b
  have ze:z=∑i,prodVec (u i) (v i):=hab.trans hu
  let p:Vec:=∑i:Fin 3,prodVec (u i) (fun j=>conj (u i j))
  have un(i:Fin 3):mass (u i)≤1:=by
    rcases hn i with h|h
    · rw [linf_mass] at h
      exact (by exact_mod_cast h :mass (u i)=1).le
    · simp [h.1,mass]
  have mconj(i:Fin 3):mass (fun j=>conj (u i j))=mass (u i):=by
    simp [mass,Complex.normSq_conj]
  have pm:mass p=∑i:Fin 3,mass (u i):=by
    unfold p
    rw [mass_orthogonal_sum 3 u (fun i j=>conj (u i j))]
    · apply sum_congr rfl;intro i _;exact mconj i
    · intro i
      rcases hn i with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h.1,by ext j;simp [h.1]⟩
    · exact ho
  have pbound:mass p≤3:=by
    rw [pm]
    have h:=sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin 3)))=>un i)
    simpa using h
  have tr:vecTrace z=∑i:Fin 3,∑j:Fin 4,u i j*v i j:=by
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
  let c:ℂ:=vecTrace z/3
  have cz:linf z (c •p)=(mass z:ℂ):=by
    rw [linf_smul,zp]
    unfold c
    rw [div_mul_eq_mul_div,Complex.mul_conj,heq]
    push_cast
    ring
  have pcz:linf (c •p) z=(mass z:ℂ):=by rw [←linf_conj,cz,Complex.conj_ofReal]
  have mc:normSq c=mass z/3:=by
    unfold c
    rw [Complex.normSq_div,heq]
    norm_num [Complex.normSq_apply]
    ring
  have mcp:mass (c •p)=normSq c*mass p:=by
    simp only [mass,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]
  have subeq:mass (z-c •p)=mass z*(mass p-3)/3:=by
    have h:linf (z-c •p) (z-c •p)=
       linf z z-linf z (c •p)-linf (c •p) z+linf (c •p) (c •p):=by
      simp only [linf,dotProduct_sub,sub_dotProduct,Pi.star_apply,Pi.sub_apply,map_sub]
      -- conjugation is additive on coordinates
      rw [show star (z-c •p)=star z-star (c •p) by ext i;simp]
      rw [sub_dotProduct,sub_dotProduct]
      ring
    simp only [linf_mass,cz,pcz,mcp,mc] at h
    have r:=congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.add_re,Complex.sub_re] at r
    linear_combination r
  have zm:0<mass z:=mass_pos hz
  have sn:mass (z-c •p)≤0:=by
    rw [subeq]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zm.le (sub_nonpos.mpr pbound)) (by norm_num)
  have sz:mass (z-c •p)=0:=le_antisymm sn (mass_nonneg _)
  have pc:z=c •p:=by
    apply sub_eq_zero.mp
    by_contra h
    linarith [mass_pos h]
  have pm3:mass p=3:=by
    rw [subeq] at sz
    have h:mass z*(mass p-3)=0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left zm.ne')
  have allmass(i:Fin 3):mass (u i)=1:=by
    have H:(∑i:Fin 3,(1-mass (u i)))=0:=by
      rw [sum_sub_distrib,←pm,pm3]
      norm_num
    have Z:=sum_eq_zero_iff_of_nonneg (fun i (_:i∈(univ:Finset (Fin 3)))=>sub_nonneg.mpr (un i)) |>.mp H i (mem_univ i)
    linarith
  let U:Matrix (Fin 4) (Fin 3) ℂ:=fun j i=>u i j
  have U1:Uᴴ*U=1:=by
    ext i j
    change linf (u i) (u j)=(1:Matrix (Fin 3) (Fin 3) ℂ) i j
    by_cases h:i=j
    · subst j;rw [linf_mass,allmass];simp
    · rw [ho i j h,Matrix.one_apply_ne h]
  let P:M4:=U*Uᴴ
  have Pherm:P.IsHermitian:=by
    change (U*Uᴴ)ᴴ=U*Uᴴ
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have Pid:P*P=P:=by
    unfold P
    calc
      _=U*(Uᴴ*U)*Uᴴ:=by simp [Matrix.mul_assoc]
      _=_:=by rw [U1,Matrix.mul_one]
  have Ptrace:P.trace=3:=by
    unfold P
    rw [Matrix.trace_mul_comm,U1,Matrix.trace_one]
    norm_num
  refine ⟨c,P,Pherm,Pid,Ptrace,?_⟩
  intro ij
  rcases ij with ⟨i,j⟩
  have pe:p (i,j)=P i j:=by
    change (∑s:Fin 3,prodVec (u s) (fun l=>conj (u s l))) (i,j)=(U*Uᴴ) i j
    rw [Matrix.mul_apply]
    rfl
  rw [pc,Pi.smul_apply,smul_eq_mul,pe]

/-- The complement of a rank-three orthogonal projection in dimension
four is physically rank one, as verified by trace equality in the
positive-semidefinite rank-one lemma. -/
theorem complementary_rank_one(P:M4)(hh:P.IsHermitian)(hid:P*P=P)(ht:P.trace=3):
    ∃u:Fin 4→ℂ,(1:M4)-P=SongChen.outer u:=by
  let Q:M4:=1-P
  have Qherm:Qᴴ=Q:=by unfold Q;rw [conjTranspose_sub,conjTranspose_one,hh]
  have Qid:Q*Q=Q:=by unfold Q;noncomm_ring [hid]
  have Qpos:Q.PosSemidef:=by
    have h:=Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [Qherm,Qid] at h
  have Qt:Q.trace=1:=by unfold Q;rw [trace_sub,trace_one,ht];norm_num
  exact SongChen.psd_rankone_of_eq Q Qpos (by rw [Qid,Qt];norm_num)

/-- A genuine matrix coefficient identity on the exposed SN3 face. -/
theorem saturated_alternating_moment {z:Vec}(hr:rankK 3 z)
    (heq:normSq (vecTrace z)=3*mass z):alternatingMoment z=0:=by
  by_cases hz:z=0
  · simp [hz,alternatingMoment,pairGap]
  obtain ⟨c,P,hh,hid,ht,hzP⟩:=saturated_projection hr hz heq
  obtain ⟨u,hu⟩:=complementary_rank_one P hh hid ht
  have hd(i:Fin 4):P i i=(1-(normSq (u i):ℂ)):=by
    have h:=congrArg (fun M:M4=>M i i) hu
    simp only [Matrix.sub_apply,Matrix.one_apply_eq,SongChen.outer_apply,Complex.mul_conj] at h
    exact (sub_eq_iff_eq_add.mp h).symm ▸ by ring
  have hf(i j:Fin 4)(hne:i≠j):P i j=-(u i*conj (u j)):=by
    have h:=congrArg (fun M:M4=>M i j) hu
    simp [Matrix.sub_apply,Matrix.one_apply_ne hne,SongChen.outer_apply] at h
    linear_combination -h
  have pg(i j:Fin 4)(hne:i≠j):pairGap z i j=
      normSq c*(1-normSq (u i)-normSq (u j)):=by
    unfold pairGap
    rw [hzP (i,i),hzP (j,j),hzP (i,j),hd i,hd j,hf i j hne]
    rw [map_mul,map_sub,map_one,Complex.conj_ofReal]
    rw [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_conj]
    have e:c*(1-(normSq (u i):ℂ))*(conj c*(1-(normSq (u j):ℂ)))=
       (c*conj c)*((1-(normSq (u i):ℂ))*(1-(normSq (u j):ℂ))):=by ring
    rw [e,Complex.mul_conj]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  unfold alternatingMoment
  rw [pg 0 1 (by decide),pg 2 3 (by decide),pg 0 2 (by decide),pg 1 3 (by decide)]
  ring

#print axioms saturated_projection
#print axioms saturated_alternating_moment
end
end ClarisseII2
