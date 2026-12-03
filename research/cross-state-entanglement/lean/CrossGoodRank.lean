module
public import CrossWordEnsemble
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
set_option linter.style.haveILetI false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
variable {m N:ℕ}

abbrev TypeFiber (f:LabelTuple m N)(t:CT m N):Type:={o:Orient N // wordType (crossWord f o)=t}
instance typeFiberFinite (f:LabelTuple m N)(t:CT m N):Fintype (TypeFiber f t):=Fintype.ofFinite _

theorem typeFiber_bound (f:LabelTuple m N)(t:CT m N):
    (Fintype.card (TypeFiber f t):ℝ)≤typeRowValue (ones m) t:=by
  classical
  by_cases h:Nonempty (TypeFiber f t)
  · let o:=Classical.choice h
    let e:TypeFiber f t≃{v:Orient N // sameType f o.val v}:=
      { toFun:=fun v=>⟨v.val,(crossWord_sameType f o.val v.val).1 (o.property.trans v.property.symm)⟩
        invFun:=fun v=>⟨v.val,((crossWord_sameType f o.val v.val).2 v.property).symm.trans o.property⟩
        left_inv:=fun v=>Subtype.ext rfl
        right_inv:=fun v=>Subtype.ext rfl }
    rw[Fintype.card_congr e]
    have he:=all_flip_sum (ones m) f o.val
    have hw (v:{v:Orient N // sameType f o.val v}):flipWeight (ones m) f o.val v.val=1:=by
      unfold flipWeight ones
      apply prod_eq_one
      intro j _
      split_ifs <;> simp
    simp_rw[hw] at he
    rw[sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    rw[he]
    apply le_of_eq
    calc
      _=typeRowValue (ones m) (wordType (crossWord f o.val)):=by
        unfold typeRowValue
        apply prod_congr rfl
        intro i _
        rw[crossWord_countA,crossWord_countB]
      _=_:=congrArg (typeRowValue (ones m)) o.property
  · letI : IsEmpty (TypeFiber f t):=not_nonempty_iff.mp h
    rw[Fintype.card_of_isEmpty,Nat.cast_zero]
    exact le_trans zero_le_one (typeRowValue_ge_one (ones m) (ones_nonneg m) t)

abbrev GoodFiber (w:Weights m)(δ:ℝ)(f:LabelTuple m N)(t:CT m N):Type:=
  {o:Orient N // wordType (crossWord f o)=t∧iidNear w.q w.a w.beta δ t}
instance goodFiberFinite (w:Weights m)(δ:ℝ)(f:LabelTuple m N)(t:CT m N):
    Fintype (GoodFiber w δ f t):=Fintype.ofFinite _

def goodRank (w:Weights m)(δ:ℝ)(f:LabelTuple m N):ℕ:=Fintype.card (GoodOrient w δ f)
def goodIndex (w:Weights m)(δ:ℝ)(f:LabelTuple m N):Fin (goodRank w δ f)≃GoodOrient w δ f:=
  (Fintype.equivFin _).symm

theorem goodRank_bound (w:Weights m){δ L:ℝ}(hL:0≤L)(f:LabelTuple m N)
    (hgood:∀t:CT m N,iidNear w.q w.a w.beta δ t→typeRowValue (ones m) t≤L):
    (goodRank w δ f:ℝ)≤(counterDimension m N:ℝ)*L:=by
  classical
  let g:GoodOrient w δ f→(Σ t:CT m N,GoodFiber w δ f t):=
    fun o=>⟨wordType (crossWord f o.val),⟨o.val,rfl,o.property⟩⟩
  have hg:Function.Injective g:=by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z:Σ t:CT m N,GoodFiber w δ f t=>z.2.val) h
  have hc:=Fintype.card_le_of_injective g hg
  rw[Fintype.card_sigma] at hc
  have hcR:(goodRank w δ f:ℝ)≤∑t:CT m N,(Fintype.card (GoodFiber w δ f t):ℝ):=by
    exact_mod_cast hc
  apply hcR.trans
  have hfiber (t:CT m N):(Fintype.card (GoodFiber w δ f t):ℝ)≤L:=by
    by_cases ht:iidNear w.q w.a w.beta δ t
    · have he:Function.Injective (fun v:GoodFiber w δ f t=>(⟨v.val,v.property.1⟩:TypeFiber f t)):=by
        intro p q h
        exact Subtype.ext (congrArg (fun z:TypeFiber f t=>z.val) h)
      exact (show (Fintype.card (GoodFiber w δ f t):ℝ)≤(Fintype.card (TypeFiber f t):ℝ) by
        exact_mod_cast Fintype.card_le_of_injective _ he).trans ((typeFiber_bound f t).trans (hgood t ht))
    · letI : IsEmpty (GoodFiber w δ f t):=⟨fun o=>ht o.property.2⟩
      rw[Fintype.card_of_isEmpty,Nat.cast_zero]
      exact hL
  calc
    _≤∑t:CT m N,L:=sum_le_sum fun t _=>hfiber t
    _=_:=by rw[sum_const,card_univ,nsmul_eq_mul,counterDimension_eq]

def goodAlice (w:Weights m)(δ:ℝ)(f:LabelTuple m N):
    Fin (goodRank w δ f)↪Word m N where
  toFun i:=(crossWord f (goodIndex w δ f i).val).1
  inj' :=by
    intro i j h
    apply (goodIndex w δ f).injective
    apply Subtype.ext
    exact crossWord_left_injective f h

def goodBob (w:Weights m)(δ:ℝ)(f:LabelTuple m N):
    Fin (goodRank w δ f)↪Word m N where
  toFun i:=(crossWord f (goodIndex w δ f i).val).2
  inj' :=by
    intro i j h
    apply (goodIndex w δ f).injective
    apply Subtype.ext
    exact crossWord_right_injective f h

def goodAmplitude (w:Weights m)(δ:ℝ)(f:LabelTuple m N)(i:Fin (goodRank w δ f)):ℝ:=
    ampWeight w f (goodIndex w δ f i).val

theorem goodRankKet (w:Weights m)(δ:ℝ)(f:LabelTuple m N):
    rankKet (goodAlice w δ f) (goodBob w δ f) (goodAmplitude w δ f)=goodKet w δ f:=by
  classical
  change (∑i:Fin (goodRank w δ f),(ampWeight w f (goodIndex w δ f i).val:ℂ) • evec (crossWord f (goodIndex w δ f i).val))=
    ∑o:Orient N,(goodWeight w δ f o:ℂ) • evec (crossWord f o)
  rw[Fintype.sum_equiv (goodIndex w δ f) _ (fun o=> (ampWeight w f o.val:ℂ) • evec (crossWord f o.val)) (fun _=>rfl)]
  have hsub:(∑o:GoodOrient w δ f,(ampWeight w f o.val:ℂ) • evec (crossWord f o.val))=
      ∑o∈univ.filter (good w δ f),(ampWeight w f o:ℂ) • evec (crossWord f o):=by
    simpa only[Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter
      (s:=(univ:Finset (Orient N))) (p:=good w δ f) (fun o=>(ampWeight w f o:ℂ) • evec (crossWord f o)))
  rw[hsub,Finset.sum_filter]
  apply sum_congr rfl
  intro o _
  unfold goodWeight
  split_ifs <;> simp

theorem goodAmplitude_mass (w:Weights m)(δ:ℝ)(f:LabelTuple m N):
    ∑i:Fin (goodRank w δ f),goodAmplitude w δ f i*goodAmplitude w δ f i=
      ∑o:Orient N,goodWeight w δ f o*goodWeight w δ f o:=by
  classical
  unfold goodAmplitude
  rw[Fintype.sum_equiv (goodIndex w δ f) _ (fun o=>ampWeight w f o.val*ampWeight w f o.val) (fun _=>rfl)]
  have hsub:(∑o:GoodOrient w δ f,ampWeight w f o.val*ampWeight w f o.val)=
      ∑o∈univ.filter (good w δ f),ampWeight w f o*ampWeight w f o:=by
    simpa only[Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter
      (s:=(univ:Finset (Orient N))) (p:=good w δ f) (fun o=>ampWeight w f o*ampWeight w f o))
  rw[hsub,Finset.sum_filter]
  apply sum_congr rfl
  intro o _
  unfold goodWeight
  split_ifs <;> simp

def baseWord (m N:ℕ):Word m N:=fun _=>none

def goodApprox (w:Weights m)(δ:ℝ)(N:ℕ):Op (WordPair m N):=
  (badMass w δ N:ℂ) • ketProj (evec (baseWord m N,baseWord m N))+
    ∑f:LabelTuple m N,ketProj (goodKet w δ f)

/-- Actual one-way LOCC preparation of the coherent typical vector
in each label block. The atypical probability is replaced by one
fixed product vector. All Alice outcomes and Bob operations are
complete on their full input spaces, including padded indices. -/
theorem goodApprox_prepare (w:Weights m)(δ:ℝ){K:ℕ}(hK:0<K)
    (hRank:∀f:LabelTuple m N,goodRank w δ f≤K):
    ∃L:DilutionMap m N K,OneWay L∧L (phi K)=goodApprox w δ N:=by
  classical
  letI : NeZero K:=⟨hK.ne'⟩
  let S:=Option (LabelTuple m N)
  let r:S→ℕ:=fun f=>match f with
    | none=>1
    | some f=>goodRank w δ f
  let e:(f:S)→Fin (r f)↪Word m N:=fun f=>match f with
    | none=>⟨fun _=>baseWord m N,fun i j _=>Subsingleton.elim i j⟩
    | some f=>goodAlice w δ f
  let b:(f:S)→Fin (r f)↪Word m N:=fun f=>match f with
    | none=>⟨fun _=>baseWord m N,fun i j _=>Subsingleton.elim i j⟩
    | some f=>goodBob w δ f
  let a:(f:S)→Fin (r f)→ℝ:=fun f=>match f with
    | none=>fun _=>Real.sqrt (badMass w δ N)
    | some f=>goodAmplitude w δ f
  have hr (f:S):r f≤K:=by
    cases f
    · change 1≤K;omega
    · exact hRank _
  have hmass:∑u:S,∑i:Fin (r u),a u i*a u i=1:=by
    unfold S
    rw[Fintype.sum_option]
    have hn:(∑i:Fin (r none),a none i*a none i)=badMass w δ N:=by
      change (∑i:Fin 1,Real.sqrt (badMass w δ N)*Real.sqrt (badMass w δ N))=_
      rw[Fin.sum_univ_one,←pow_two,Real.sq_sqrt (badMass_nonneg w δ N)]
    rw[hn]
    have hs:(∑f:LabelTuple m N,∑i:Fin (r (some f)),a (some f) i*a (some f) i)=goodMass w δ N:=by
      unfold goodMass
      exact sum_congr rfl fun f _=>goodAmplitude_mass w δ f
    rw[hs,add_comm,mass_partition]
  obtain ⟨L,hL,he⟩:=prepare_rank_family r hr e b a (baseWord m N) hmass
  refine ⟨L,hL,?_⟩
  rw[he]
  unfold S
  rw[Fintype.sum_option]
  have hn:rankKet (e none) (b none) (a none)=
      (Real.sqrt (badMass w δ N):ℂ) • evec (baseWord m N,baseWord m N):=by
    unfold rankKet
    change (∑i:Fin 1,(Real.sqrt (badMass w δ N):ℂ) • evec (baseWord m N,baseWord m N))=_
    rw[Fin.sum_univ_one]
  rw[hn,proj_outer,outer_smul_l,outer_smul_r,Complex.conj_ofReal,smul_smul,
    ←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (badMass_nonneg w δ N),←proj_outer]
  unfold goodApprox
  congr 1
  apply sum_congr rfl
  intro f _
  rw[show rankKet (e (some f)) (b (some f)) (a (some f))=goodKet w δ f from goodRankKet w δ f]

#print axioms goodRank_bound
#print axioms goodApprox_prepare
end
end Cross
end General
end PlatypusPPT
