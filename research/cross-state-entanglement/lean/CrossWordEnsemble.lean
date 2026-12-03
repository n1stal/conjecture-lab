module
public import CrossCyclic
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
variable {m N:ℕ}

theorem crossWord_left_injective (f:LabelTuple m N):
    Function.Injective (fun o:Orient N=>(crossWord f o).1):=by
  intro o p h
  funext j
  have he:=congrFun h j
  change (crossLabel (f j) (o j)).1=(crossLabel (f j) (p j)).1 at he
  cases ho:o j <;> cases hp:p j <;> simp_all[crossLabel]
theorem crossWord_right_injective (f:LabelTuple m N):
    Function.Injective (fun o:Orient N=>(crossWord f o).2):=by
  intro o p h
  funext j
  have he:=congrFun h j
  change (crossLabel (f j) (o j)).2=(crossLabel (f j) (p j)).2 at he
  cases ho:o j <;> cases hp:p j <;> simp_all[crossLabel]

def orientKet (f:LabelTuple m N)(a:Orient N→ℝ):WordPair m N→ℂ:=
  ∑o:Orient N,(a o:ℂ) • evec (crossWord f o)

theorem orientKet_at (f g:LabelTuple m N)(a:Orient N→ℝ)(o:Orient N):
    orientKet f a (crossWord g o)=if f=g then (a o:ℂ) else 0:=by
  classical
  unfold orientKet
  simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,evec]
  by_cases h:f=g
  · subst g
    rw[Finset.sum_eq_single o]
    · simp
    · intro p _ hp
      have he:crossWord f o≠crossWord f p:=fun h=>hp (crossWord_inj h).2.symm
      simp[he]
    · simp
  · rw[ite_eq_right h]
    apply sum_eq_zero
    intro p _
    have he:crossWord g o≠crossWord f p:=fun h'=>h (crossWord_inj h').1.symm
    simp[he]

theorem orientKet_off (f:LabelTuple m N)(a:Orient N→ℝ)(p:WordPair m N)(hp:¬isCross p):
    orientKet f a p=0:=by
  unfold orientKet
  simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,evec]
  apply sum_eq_zero
  intro o _
  simp[show p≠crossWord f o from fun h=>hp ⟨f,o,h⟩]

theorem orientKet_add (f:LabelTuple m N)(a b:Orient N→ℝ):
    orientKet f (fun o=>a o+b o)=orientKet f a+orientKet f b:=by
  funext p
  simp[orientKet,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

theorem orientKet_inner (f:LabelTuple m N)(a b:Orient N→ℝ):
    inner (orientKet f a) (orientKet f b)=((∑o:Orient N,a o*b o:ℝ):ℂ):=by
  classical
  unfold orientKet
  rw[inner_sum_l]
  simp only[inner_smul_l,inner_sum_r,inner_smul_r,Complex.conj_ofReal,inner_evec,
    mul_ite,mul_zero,mul_one,←Complex.ofReal_mul,Complex.ofReal_sum]
  apply sum_congr rfl
  intro o _
  rw[Finset.sum_eq_single o]
  · simp[mul_comm]
  · intro p _ hp
    have he:crossWord f o≠crossWord f p:=fun h=>hp (crossWord_inj h).2.symm
    simp[he]
  · simp

theorem orientKet_trace (f:LabelTuple m N)(a:Orient N→ℝ):
    trR (ketProj (orientKet f a))=∑o:Orient N,a o*a o:=by
  rw[trR,proj_outer,trace_outer,orientKet_inner,Complex.ofReal_re]

def ampWeight (w:Weights m)(f:LabelTuple m N)(o:Orient N):ℝ:=
  amplitudeWeight w.q w.a w.beta f o

def fullKet (w:Weights m)(f:LabelTuple m N):WordPair m N→ℂ:=
  orientKet f (ampWeight w f)

theorem full_state_ensemble (w:Weights m):
    wordTensor w.state N=∑f:LabelTuple m N,ketProj (fullKet w f):=by
  classical
  rw[state_as_pair_all w]
  ext p q
  by_cases hp:isCross p
  · obtain ⟨g,o,rfl⟩:=hp
    by_cases hq:isCross q
    · obtain ⟨h,v,rfl⟩:=hq
      rw[pairTensor_cross]
      simp only[Matrix.sum_apply,fullKet,proj_outer,outer_apply,orientKet_at,apply_ite conj,Complex.conj_ofReal,map_zero]
      by_cases he:g=h
      · subst h
        rw[Finset.sum_eq_single g]
        · simp[ampWeight,←Complex.ofReal_mul]
        · intro i _ hi;simp[hi]
        · simp
      · rw[ite_eq_right he]
        symm
        apply sum_eq_zero
        intro i _
        by_cases hi:i=g
        · subst i;simp[he]
        · simp[hi]
    · rw[wordTensor_nonCross_right
        (pairState_density w.q_prob_all w.a_nonneg w.beta_nonneg w.a_beta_total).1
        (pairState_nonCross w.q w.a w.beta) _ _ hq]
      simp[Matrix.sum_apply,fullKet,orientKet_off _ _ _ hq]
  · rw[wordTensor_nonCross (pairState_nonCross w.q w.a w.beta) _ _ hp]
    simp[Matrix.sum_apply,fullKet,orientKet_off _ _ _ hp]

/-- Summation over the actual cross-basis subspace, with an explicit
bijection replacing only the index set and preserving matrix entries. -/
theorem sum_cross_basis {H:Type}[AddCommMonoid H](F:WordPair m N→H)
    (hF:∀p,¬isCross p→F p=0):
    (∑p:WordPair m N,F p)=∑f:LabelTuple m N,∑o:Orient N,F (crossWord f o):=by
  classical
  let S:=univ.filter (isCross (m:=m) (N:=N))
  have h:(∑p:WordPair m N,F p)=∑p∈S,F p:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro p _ hp
    exact hF p (by simpa[S] using hp)
  rw[h,←Fintype.sum_prod_type' (fun f o=>F (crossWord f o))]
  symm
  apply sum_bij (fun p:(LabelTuple m N)×Orient N=>fun _=>crossWord p.1 p.2)
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,p.1,p.2,rfl⟩
  · rintro ⟨f,o⟩ _ ⟨g,p⟩ _ h
    exact Prod.ext (crossWord_inj h).1 (crossWord_inj h).2
  · intro p hp
    obtain ⟨f,o,rfl⟩:=(mem_filter.mp hp).2
    exact ⟨(f,o),mem_univ _,rfl⟩
  · intro p _
    rfl

theorem typeMass_ensemble (w:Weights m)(t:CT m N):
    typeMass t (wordTensor w.state N)=
      ∑f:LabelTuple m N,∑o:Orient N,
        if wordType (crossWord f o)=t then ampWeight w f o*ampWeight w f o else 0:=by
  rw[typeMass_diag,sum_filter]
  have he:=sum_cross_basis (fun p:WordPair m N=>if wordType p=t then (wordTensor w.state N p p).re else 0)
    (fun p hp=>by
      rw[state_as_pair_all w,wordTensor_nonCross (pairState_nonCross w.q w.a w.beta) _ _ hp]
      simp)
  rw[he]
  simp_rw[state_as_pair_all w,pairTensor_diag_cross,Complex.ofReal_re,ampWeight]

theorem total_amp_mass (w:Weights m):
    ∑f:LabelTuple m N,∑o:Orient N,ampWeight w f o*ampWeight w f o=1:=by
  have h:=trR_density (wordTensor_density (state_density w) N)
  rw[full_state_ensemble] at h
  unfold trR at h
  rw[Matrix.trace_sum,Complex.re_sum] at h
  have he (f:LabelTuple m N):((ketProj (fullKet w f)).trace).re=∑o:Orient N,ampWeight w f o*ampWeight w f o:=
    orientKet_trace f _
  simpa only[he] using h

def good (w:Weights m)(δ:ℝ)(f:LabelTuple m N)(o:Orient N):Prop:=
  iidNear w.q w.a w.beta δ (wordType (crossWord f o))
instance goodDecidable (w:Weights m)(δ:ℝ)(f:LabelTuple m N)(o:Orient N):Decidable (good w δ f o):=
  Classical.propDecidable _

abbrev GoodOrient (w:Weights m)(δ:ℝ)(f:LabelTuple m N):Type:={o:Orient N // good w δ f o}

def goodWeight (w:Weights m)(δ:ℝ)(f:LabelTuple m N)(o:Orient N):ℝ:=
  if good w δ f o then ampWeight w f o else 0
def badWeight (w:Weights m)(δ:ℝ)(f:LabelTuple m N)(o:Orient N):ℝ:=
  if good w δ f o then 0 else ampWeight w f o

def goodKet (w:Weights m)(δ:ℝ)(f:LabelTuple m N):WordPair m N→ℂ:=
  orientKet f (goodWeight w δ f)
def badKet (w:Weights m)(δ:ℝ)(f:LabelTuple m N):WordPair m N→ℂ:=
  orientKet f (badWeight w δ f)

theorem full_good_bad (w:Weights m)(δ:ℝ)(f:LabelTuple m N):
    fullKet w f=goodKet w δ f+badKet w δ f:=by
  unfold fullKet goodKet badKet
  rw[←orientKet_add]
  congr 1
  funext o
  unfold goodWeight badWeight
  split_ifs <;> simp

def goodMass (w:Weights m)(δ:ℝ)(N:ℕ):ℝ:=
  ∑f:LabelTuple m N,∑o:Orient N,goodWeight w δ f o*goodWeight w δ f o
def badMass (w:Weights m)(δ:ℝ)(N:ℕ):ℝ:=
  ∑f:LabelTuple m N,∑o:Orient N,badWeight w δ f o*badWeight w δ f o

theorem mass_partition (w:Weights m)(δ:ℝ)(N:ℕ):
    goodMass w δ N+badMass w δ N=1:=by
  unfold goodMass badMass
  rw[←sum_add_distrib]
  simp_rw[←sum_add_distrib]
  have he (f:LabelTuple m N)(o:Orient N):
      goodWeight w δ f o*goodWeight w δ f o+badWeight w δ f o*badWeight w δ f o=
        ampWeight w f o*ampWeight w f o:=by unfold goodWeight badWeight;split_ifs <;> simp
  simp_rw[he]
  exact total_amp_mass w
theorem goodMass_nonneg (w:Weights m)(δ:ℝ)(N:ℕ):0≤goodMass w δ N:=by
  unfold goodMass;exact sum_nonneg fun f _=>sum_nonneg fun o _=>mul_self_nonneg _
theorem badMass_nonneg (w:Weights m)(δ:ℝ)(N:ℕ):0≤badMass w δ N:=by
  unfold badMass;exact sum_nonneg fun f _=>sum_nonneg fun o _=>mul_self_nonneg _

theorem badMass_tail (w:Weights m){δ:ℝ}(hδ:0<δ):
    badMass w δ N≤4*(m:ℝ)*Real.exp (-(min (δ/2) (1/2))*δ*(N:ℝ)/2):=by
  classical
  have he:badMass w δ N=
      ∑t∈univ.filter (fun t:CT m N=>¬iidNear w.q w.a w.beta δ t),
        typeMass t (wordTensor w.state N):=by
    simp only[typeMass_ensemble,sum_filter]
    have hsum (t:CT m N):
        (if ¬iidNear w.q w.a w.beta δ t then ∑f:LabelTuple m N,∑o:Orient N,
          if wordType (crossWord f o)=t then ampWeight w f o*ampWeight w f o else 0 else 0)=
        ∑f:LabelTuple m N,∑o:Orient N,
          if ¬iidNear w.q w.a w.beta δ t∧wordType (crossWord f o)=t then ampWeight w f o*ampWeight w f o else 0:=by
      by_cases h:iidNear w.q w.a w.beta δ t <;> simp[h]
    simp_rw[hsum]
    rw[sum_comm]
    unfold badMass
    apply sum_congr rfl
    intro f _
    rw[sum_comm]
    apply sum_congr rfl
    intro o _
    rw[Finset.sum_eq_single (wordType (crossWord f o))]
    · unfold badWeight good
      split_ifs <;> simp_all
    · intro t _ h;simp[Ne.symm h]
    · simp
  rw[he,state_as_pair_all w]
  exact iid_atypical_mass w.q_prob_all w.a_nonneg w.beta_nonneg w.a_beta_total hδ

#print axioms full_state_ensemble
#print axioms badMass_tail
end
end Cross
end General
end PlatypusPPT
