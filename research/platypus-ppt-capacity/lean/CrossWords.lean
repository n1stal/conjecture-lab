module
public import TypeCompression
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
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

def crossWord (f:LabelTuple m N) (o:Orient N):WordPair m N:=
    (fun i=>(crossLabel (f i) (o i)).1,fun i=>(crossLabel (f i) (o i)).2)
theorem crossWord_site (f:LabelTuple m N) (o:Orient N) (j:Fin N):
    sitePair (crossWord f o) j=crossLabel (f j) (o j):=rfl

theorem crossWord_inj{f g:LabelTuple m N}{o p:Orient N}(h:crossWord f o=crossWord g p):f=g∧o=p:=by
  have hh (j:Fin N):(f j=g j∧o j=p j):=
    crossLabel_inj (by rw[←crossWord_site,←crossWord_site,h])
  exact ⟨funext fun j=>(hh j).1,funext fun j=>(hh j).2⟩

def isCross (p:WordPair m N):Prop:=∃f:LabelTuple m N,∃o:Orient N,p=crossWord f o
instance isCrossDecidable (p:WordPair m N):Decidable (isCross p):=Classical.propDecidable _

theorem isCross_iff (p:WordPair m N):isCross p↔∀j:Fin N,∃i u,sitePair p j=crossLabel i u:=by
  constructor
  · rintro ⟨f,o,rfl⟩ j
    exact ⟨f j,o j,rfl⟩
  · intro h
    choose f o he using h
    refine ⟨f,o,?_⟩
    apply Prod.ext
    · funext j
      exact congrArg (fun z:Bip m=>z.1) (he j)
    · funext j
      exact congrArg (fun z:Bip m=>z.2) (he j)

theorem crossWord_countA (f:LabelTuple m N) (o:Orient N) (i:Fin m):
    ((wordType (crossWord f o)).1 i).val=(aliceSlots f o i).card:=by
  change (univ.filter (fun j:Fin N=>(crossLabel (f j) (o j)).1=some i)).card=_
  congr 1
  ext j
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,aliceSlots,slots]
  cases h:o j <;> simp[crossLabel,h]
theorem crossWord_countB (f:LabelTuple m N) (o:Orient N) (i:Fin m):
    ((wordType (crossWord f o)).2 i).val=(bobSlots f o i).card:=by
  change (univ.filter (fun j:Fin N=>(crossLabel (f j) (o j)).2=some i)).card=_
  congr 1
  ext j
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,bobSlots,slots]
  cases h:o j <;> simp[crossLabel,h]

theorem crossWord_sameType (f:LabelTuple m N) (o p:Orient N):
    wordType (crossWord f o)=wordType (crossWord f p)↔sameType f o p:=by
  constructor
  · intro h i
    rw[←crossWord_countA,←crossWord_countA,h]
  · intro h
    apply Prod.ext <;> funext i <;> apply Fin.ext
    · rw[crossWord_countA,crossWord_countA,h i]
    · rw[crossWord_countB,crossWord_countB,sameType_bob h i]

theorem wordTensor_nonCross{X:Op (Bip m)}(hX:∀p q, (¬∃i u,p=crossLabel i u)→X p q=0)
    (p q:WordPair m N) (hp:¬isCross p):wordTensor X N p q=0:=by
  rw[isCross_iff] at hp
  obtain ⟨j,hj⟩:=not_forall.mp hp
  unfold wordTensor
  exact Finset.prod_eq_zero (mem_univ j) (hX _ _ hj)

theorem wordTensor_nonCross_right{X:Op (Bip m)}(hH:X.PosSemidef)
    (hX:∀p q, (¬∃i u,p=crossLabel i u)→X p q=0)
    (p q:WordPair m N) (hq:¬isCross q):wordTensor X N p q=0:=by
  have h:wordTensor X N q p=0:=wordTensor_nonCross hX q p hq
  have he:conj (wordTensor X N q p)=wordTensor X N p q:=by exact congrFun (congrFun (wordTensor_psd hH N).isHermitian p) q
  rw[h,map_zero] at he;exact he.symm

theorem witnessTensor_cross (y:Coeff m) (f g:LabelTuple m N) (o p:Orient N):
    wordTensor (typeWitness y) N (crossWord f o) (crossWord g p)=
      if f=g then (flipWeight y f o p:ℂ) else 0:=by
  unfold wordTensor
  simp only[crossWord_site,typeWitness_cross]
  by_cases h:f=g
  · subst g
    simp only[ite_true,flipWeight,Complex.ofReal_prod,Complex.ofReal_one]
    apply prod_congr rfl
    intro j _;by_cases e:o j=p j <;> simp[e]
  · obtain ⟨j,hj⟩:∃j,f j≠g j:=by by_contra! h';apply h;exact funext h'
    rw[ite_eq_right h]
    exact prod_eq_zero (mem_univ j) (by simp[hj])

def amplitudeWeight (q:Coeff m) (a:ℝ) (b:Coeff m) (f:LabelTuple m N) (o:Orient N):ℝ:=
    ∏j:Fin N,Real.sqrt (orientationProb q a b (f j) (o j))

theorem amplitudeWeight_count (q:Coeff m) (a:ℝ) (b:Coeff m) (f:LabelTuple m N) (o:Orient N):
    amplitudeWeight q a b f o=
      ∏i:Fin m,(Real.sqrt (b i))^((aliceSlots f o i).card)*
        (Real.sqrt (a*q i))^((bobSlots f o i).card):=by
  unfold amplitudeWeight
  have h:(∏j:Fin N,Real.sqrt (orientationProb q a b (f j) (o j)))=
      ∏c:Fin m×Bool,∏j∈(univ:Finset (Fin N)).filter (fun j=>(f j,o j)=c),
        Real.sqrt (orientationProb q a b c.1 c.2):=
    (Finset.prod_fiberwise' (univ:Finset (Fin N)) (fun j=>(f j,o j))
      (fun c:Fin m×Bool=>Real.sqrt (orientationProb q a b c.1 c.2))).symm
  rw[h,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  have hb:∏u:Bool,∏j∈(univ:Finset (Fin N)).filter (fun j=>(f j,o j)=(i,u)),
      Real.sqrt (orientationProb q a b i u)=
      (∏j∈bobSlots f o i,Real.sqrt (a*q i))*(∏j∈aliceSlots f o i,Real.sqrt (b i)):=by
    have hu:(univ:Finset Bool)={false,true}:=by decide
    rw[hu]
    simp[prod_insert,slots,aliceSlots,bobSlots,orientationProb,Prod.mk.injEq]
  rw[hb,prod_const,prod_const,mul_comm]

theorem amplitudeWeight_same{q:Coeff m}{a:ℝ}{b:Coeff m}{f:LabelTuple m N}{o p:Orient N}(h:sameType f o p):
    amplitudeWeight q a b f o=amplitudeWeight q a b f p:=by
  rw[amplitudeWeight_count,amplitudeWeight_count]
  apply prod_congr rfl
  intro i _;rw[h i,sameType_bob h i]

theorem pairTensor_cross (q:Coeff m) (a:ℝ) (b:Coeff m) (f g:LabelTuple m N) (o p:Orient N):
    wordTensor (pairState q a b) N (crossWord f o) (crossWord g p)=
      if f=g then ((amplitudeWeight q a b f o*amplitudeWeight q a b f p:ℝ):ℂ) else 0:=by
  unfold wordTensor
  simp only[crossWord_site,pairState_cross]
  by_cases h:f=g
  · subst g
    simp only[ite_true,amplitudeWeight,Complex.ofReal_mul,Complex.ofReal_prod,←Finset.prod_mul_distrib]
  · obtain ⟨j,hj⟩:∃j,f j≠g j:=by by_contra! h';apply h;exact funext h'
    rw[ite_eq_right h]
    exact prod_eq_zero (mem_univ j) (by simp[hj])

theorem pairTensor_diag_cross (q:Coeff m) (a:ℝ) (b:Coeff m) (f:LabelTuple m N) (o:Orient N):
    wordTensor (pairState q a b) N (crossWord f o) (crossWord f o)=
      ((amplitudeWeight q a b f o*amplitudeWeight q a b f o:ℝ):ℂ):=by
  rw[pairTensor_cross,ite_eq_left rfl]


#print axioms witnessTensor_cross
#print axioms pairTensor_cross
#print axioms crossWord_sameType

end
end General
end PlatypusPPT
