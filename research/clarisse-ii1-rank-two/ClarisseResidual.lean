module
public import ClarisseTwirl
public import ClarisseStar
public import ClarisseSparse

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000
variable {I:Type*}[Fintype I][DecidableEq I][Nonempty I]

/-- An actual rank-two complex Gram amplitude, not merely a
correlation or Schmidt-norm surrogate. -/
def gramAmplitude (b:ℝ)(a:I→ℝ)(v:I→Fin 2→ℂ):I×I→ℂ:=
  fun p=>(Real.sqrt b:ℂ)*(Real.sqrt (a p.1):ℂ)*(Real.sqrt (a p.2):ℂ)*
    linf (v p.1) (v p.2)

theorem gramAmplitude_rank (b:ℝ)(a:I→ℝ)(v:I→Fin 2→ℂ):
    rankK 2 (gramAmplitude b a v):=by
  refine ⟨fun k i=>(Real.sqrt b:ℂ)*(Real.sqrt (a i):ℂ)*conj (v i k),
    fun k j=>(Real.sqrt (a j):ℂ)*v j k,?_⟩
  ext p
  simp only [gramAmplitude,linf,dotProduct,Pi.star_apply,Complex.star_def,
    Finset.sum_apply,prodVec,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem gramAmplitude_diag {b:ℝ}{a:I→ℝ}{v:I→Fin 2→ℂ}
    (ha:∀i,0<a i)(hv:∀i,mass (v i)=1)(i:I):
    gramAmplitude b a v (i,i)=(Real.sqrt b*a i:ℝ):=by
  have he:linf (v i) (v i)=1:=by rw [linf_mass,hv];norm_num
  unfold gramAmplitude
  simp only [he,mul_one]
  have hs:((Real.sqrt (a i):ℂ))^2=(a i:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (ha i).le]
  rw [mul_assoc,←pow_two,hs,Complex.ofReal_mul]

theorem gramAmplitude_norm {b:ℝ}{a:I→ℝ}{v:I→Fin 2→ℂ}{n:I→Fin 3→ℝ}
    (hb:0≤b)(ha:∀i,0<a i)(hv:∀i,dyad (v i) (v i)=blochMatrix (n i))
    (p:I×I):
    normSq (gramAmplitude b a v p)=b*a p.1*a p.2*(1+dot3 (n p.1) (n p.2))/2:=by
  unfold gramAmplitude
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,Real.sq_sqrt hb,
    Real.sq_sqrt (ha p.1).le,Real.sq_sqrt (ha p.2).le]
  rw [bloch_inner_norm (hv p.1) (hv p.2)]
  simp only [Real.mul_self_sqrt hb,Real.mul_self_sqrt (ha p.1).le,Real.mul_self_sqrt (ha p.2).le]
  ring

def offPanel : Mat I I:=diagonal (fun p:I×I=>if p.1=p.2 then 0 else 1)
theorem panels_sum : (diagPanel:Mat I I)+offPanel=1:=by
  ext p q
  by_cases h:p=q
  · subst q;by_cases hp:p.1=p.2 <;> simp [diagPanel,offPanel,hp]
  · simp [diagPanel,offPanel,Matrix.diagonal_apply,Matrix.one_apply,h]
theorem offPanel_SN2 : schmidtK 2 (offPanel:Mat I I):=by
  have h:=SN2_diagonal (A:=I) (B:=I) (fun p=>if p.1=p.2 then 0 else 1)
    (fun p=>by split_ifs <;> norm_num)
  convert h using 1
  unfold offPanel
  apply congrArg diagonal
  funext p
  by_cases hp:p.1=p.2 <;> simp [hp]

/-- Convert the finite Bloch ensemble into exact Schmidt-2 physical rays;
every remaining offdiagonal identity population is nonnegative. -/
theorem residual_block_SN2 {b:ℝ}{a:I→ℝ}(hb:0<b)(ha:∀i,0<a i)
    (hEnv:blochEnvelope a (2/b)):
    schmidtK 2 (offPanel+b •dyad (diagVec a) (diagVec a)):=by
  classical
  obtain ⟨N,w,n,hw,hw1,hn,hcap⟩:=hEnv
  choose v hv hmass using fun s i=>bloch_pure (n s i) (hn s i)
  let amp (s:Fin N):I×I→ℂ:=gramAmplitude b a (v s)
  let Y:Mat I I:=∑s,w s •rayTwirl (amp s)
  let pop (p:I×I):ℝ:=∑s,w s*normSq (amp s p)
  let d (p:I×I):ℝ:=if p.1=p.2 then 0 else 1-pop p
  have popformula (p:I×I):
      pop p=(b/2)*(a p.1*a p.2*(1+∑s,w s*dot3 (n s p.1) (n s p.2))):=by
    unfold pop
    calc
      _=∑s,(b/2)*(a p.1*a p.2)*(w s+w s*dot3 (n s p.1) (n s p.2)):=by
        apply sum_congr rfl
        intro s _
        rw [show normSq (amp s p)=_ from gramAmplitude_norm hb.le ha (hv s) p]
        ring
      _=_:=by rw [←mul_sum,sum_add_distrib,hw1];ring
  have hd (p:I×I):0≤d p:=by
    by_cases h:p.1=p.2
    · simp [d,h]
    have e:=hcap p.1 p.2 h
    have hsum:a p.1*a p.2*(1+∑s,w s*dot3 (n s p.1) (n s p.2))≤2/b:=by
      nlinarith only [e]
    have hmul:=mul_le_mul_of_nonneg_left hsum (by positivity :0≤b/2)
    have h1:b/2*(2/b)=1:=by field_simp [hb.ne']
    rw [h1,←popformula] at hmul
    simp [d,h]
    exact hmul
  have hY:schmidtK 2 Y:=by
    apply SN2_sum
    intro s
    exact SNk_smul (rayTwirl_SN2 (gramAmplitude_rank b a (v s))) _ (hw s)
  have hD:schmidtK 2 (diagonal (fun p=>(d p:ℂ))):=SN2_diagonal d hd
  have cd (s:Fin N)(p:I×I)(hp:p.1=p.2):amp s p=(Real.sqrt b*a p.1:ℝ):=by
    have e:p=(p.1,p.1):=Prod.ext rfl hp.symm
    rw [e]
    exact gramAmplitude_diag ha (hmass s) _
  have yd (p q:I×I)(hp:p.1=p.2)(hq:q.1=q.2):
      Y p q=(b*a p.1*a q.1:ℝ):=by
    unfold Y
    simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
    have he (s:Fin N):rayTwirl (amp s) p q=(b*a p.1*a q.1:ℝ):=by
      rw [rayTwirl_entry,ite_eq_left (Or.inl ⟨hp,hq⟩),cd s p hp,cd s q hq,Complex.conj_ofReal,←Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      have hs:=Real.sq_sqrt hb.le
      calc
        _=(Real.sqrt b)^2*a p.1*a q.1:=by ring
        _=_:=by rw [hs]
    simp_rw [he]
    rw [←sum_mul,←Complex.ofReal_sum,hw1]
    simp
  have yp (p:I×I):Y p p=(pop p:ℂ):=by
    unfold Y pop
    rw [Complex.ofReal_sum]
    simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
    apply sum_congr rfl;intro s _
    rw [rayTwirl_entry,ite_eq_left (Or.inr rfl),Complex.mul_conj,Complex.ofReal_mul]
  have yz (p q:I×I)(hpq:p≠q)(hd:¬(p.1=p.2∧q.1=q.2)):Y p q=0:=by
    unfold Y
    simp [Matrix.sum_apply,Matrix.smul_apply,rayTwirl_entry,hpq,hd]
  have final:Y+diagonal (fun p=>(d p:ℂ))=offPanel+b •dyad (diagVec a) (diagVec a):=by
    ext p q
    by_cases hpq:p=q
    · subst q
      by_cases hp:p.1=p.2
      · rw [Matrix.add_apply,yd p p hp hp]
        simp [d,hp,offPanel,diagVec,dyad_apply,Complex.real_smul]
        push_cast
        ring
      · rw [Matrix.add_apply,yp p]
        simp [d,hp,offPanel,diagVec,dyad_apply]
    · by_cases hd':p.1=p.2∧q.1=q.2
      · rw [Matrix.add_apply,yd p q hd'.1 hd'.2]
        simp [Matrix.diagonal_apply,hpq,offPanel,diagVec,hd'.1,hd'.2,dyad_apply,Complex.real_smul]
        push_cast
        ring
      · rw [Matrix.add_apply,yz p q hpq hd']
        by_cases hp:p.1=p.2 <;> by_cases hq:q.1=q.2 <;>
          simp_all [Matrix.diagonal_apply,offPanel,diagVec,dyad_apply]
  rw [←final]
  exact SN2_add hY hD

/-- The full Schmidt-2 white-noise endpoint for all Schmidt diagonal
amplitudes, with finite physical decomposition. -/
theorem diagonal_pure_fourteen (a:I→ℝ)(ha:∀i,0<a i)(hm:∑i,(a i)^2=1):
    schmidtK 2 ((1:Mat I I)+(14:ℝ) •dyad (diagVec a) (diagVec a)):=by
  rcases alpha_split (fun i=>sq_pos_of_pos (ha i)) hm with h|⟨alpha,h1,h14,hF⟩
  · have hs:=sparse_block_SN2 a 14 (by norm_num) ha h
    have hor:=SN2_add hs (offPanel_SN2 (I:=I))
    have eq:(diagPanel+(14:ℝ) •dyad (diagVec a) (diagVec a))+offPanel=
        (1:Mat I I)+(14:ℝ) •dyad (diagVec a) (diagVec a):=by
      rw [add_right_comm,panels_sum]
    rwa [eq] at hor
  let b:=14-alpha
  have hb:0<b:=by dsimp [b];linarith
  have hEnv:blochEnvelope a (2/b):=root_blochEnvelope ha hm h1 h14 hF
  have hs:=sparse_block_SN2 a alpha (by linarith) ha hF.le
  have hr:=residual_block_SN2 hb ha hEnv
  have hh:=SN2_add hs hr
  have eq:(diagPanel+alpha •dyad (diagVec a) (diagVec a))+
      (offPanel+b •dyad (diagVec a) (diagVec a))=
      (1:Mat I I)+(14:ℝ) •dyad (diagVec a) (diagVec a):=by
    rw [add_add_add_comm,panels_sum,←add_smul]
    have hab:alpha+b=14:=by dsimp [b];ring
    rw [hab]
  rwa [eq] at hh

#print axioms residual_block_SN2
#print axioms diagonal_pure_fourteen
end
end ClarisseK2

