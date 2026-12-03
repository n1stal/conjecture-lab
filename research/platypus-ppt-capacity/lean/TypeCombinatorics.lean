module
public import ProfileReach
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
open Finset
open scoped BigOperators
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

abbrev LabelTuple (m N:ℕ):Type:=Fin N→Fin m
abbrev Orient (N:ℕ):Type:=Fin N→Bool

def slots (f:LabelTuple m N) (o:Orient N) (i:Fin m) (u:Bool):Finset (Fin N):=
    univ.filter (fun j=>f j=i∧o j=u)

def aliceSlots (f:LabelTuple m N) (o:Orient N) (i:Fin m):Finset (Fin N):=slots f o i true
def bobSlots (f:LabelTuple m N) (o:Orient N) (i:Fin m):Finset (Fin N):=slots f o i false

theorem mem_slots (f:LabelTuple m N) (o:Orient N) (i:Fin m) (u:Bool) (j:Fin N):
    j∈slots f o i u↔f j=i∧o j=u:=by simp[slots]

theorem slots_disjoint (f:LabelTuple m N) (o:Orient N) (i:Fin m):
    Disjoint (aliceSlots f o i) (bobSlots f o i):=by
  rw[disjoint_left]
  intro j hA hB
  have eA: o j=true:=(mem_slots f o i true j).1 hA |>.2
  have eB: o j=false:=(mem_slots f o i false j).1 hB |>.2
  simp_all

def sameType (f:LabelTuple m N) (o p:Orient N):Prop:=
    ∀i:Fin m,(aliceSlots f o i).card=(aliceSlots f p i).card
instance sameTypeDecidable (f:LabelTuple m N) (o p:Orient N):Decidable (sameType f o p):=Classical.propDecidable _

theorem labelPartition (f:LabelTuple m N) (o:Orient N) (i:Fin m):
    aliceSlots f o i∪bobSlots f o i=univ.filter (fun j=>f j=i):=by
  ext j
  simp[aliceSlots,bobSlots,slots]
  cases h:o j <;> simp

theorem sameType_bob{f:LabelTuple m N}{o p:Orient N}(h:sameType f o p) (i:Fin m):
    (bobSlots f o i).card=(bobSlots f p i).card:=by
  have h1:=(congrArg Finset.card (labelPartition f o i))
  have h2:=(congrArg Finset.card (labelPartition f p i))
  rw[card_union_of_disjoint (slots_disjoint f o i)] at h1
  rw[card_union_of_disjoint (slots_disjoint f p i)] at h2
  have ha:=h i
  omega

/-- A separate swap chooses equally many old-Alice and old-Bob
coordinates for each fixed classical Kraus label. Actual type
preservation is exactly this balanced-swap condition. -/
abbrev LocalFlips{I:Type}[Fintype I][DecidableEq I] (A B:Finset I):Type:=
    {p:Finset I×Finset I // p.1⊆A∧p.2⊆B∧p.1.card=p.2.card}
instance localFlipsFintype{I:Type}[Fintype I][DecidableEq I] (A B:Finset I):Fintype (LocalFlips A B):=by
  unfold LocalFlips;infer_instance
instance localFlipsEq{I:Type}[Fintype I][DecidableEq I] (A B:Finset I):DecidableEq (LocalFlips A B):=by
  unfold LocalFlips;infer_instance

abbrev FlipPlan (f:LabelTuple m N) (o:Orient N):Type:=
    ∀i:Fin m,LocalFlips (aliceSlots f o i) (bobSlots f o i)

def flipsOf (f:LabelTuple m N) (o:Orient N) (p:{p:Orient N // sameType f o p}):FlipPlan f o:=
  fun i=>⟨(aliceSlots f o i\aliceSlots f p.val i,aliceSlots f p.val i\aliceSlots f o i),
    sdiff_subset,
    by intro j hj;have ht:=(mem_sdiff.mp hj);have hA:=(mem_slots f p.val i true j).1 ht.1
       apply (mem_slots f o i false j).2
       refine ⟨hA.1,?_⟩
       cases he:o j
       ·rfl
       ·exfalso;exact ht.2 ((mem_slots f o i true j).2 ⟨hA.1,he⟩),
    by rw[card_sdiff,card_sdiff,p.property i,inter_comm]⟩

def orientOf{f:LabelTuple m N}{o:Orient N}(P:FlipPlan f o):Orient N:=
  fun j=>if o j then decide (j∉(P (f j)).val.1) else decide (j∈(P (f j)).val.2)

theorem orientOf_alice{f:LabelTuple m N}{o:Orient N}(P:FlipPlan f o) (i:Fin m):
    aliceSlots f (orientOf P) i=(aliceSlots f o i\(P i).val.1)∪(P i).val.2:=by
  ext j
  simp only[mem_union,mem_sdiff]
  have hA:j∈(P i).val.1→f j=i∧o j=true:=fun h=>(mem_slots f o i true j).1 ((P i).property.1 h)
  have hB:j∈(P i).val.2→f j=i∧o j=false:=fun h=>(mem_slots f o i false j).1 ((P i).property.2.1 h)
  change j∈slots f (orientOf P) i true ↔ (j∈slots f o i true∧j∉(P i).val.1)∨j∈(P i).val.2
  rw[mem_slots,mem_slots]
  by_cases hf:f j=i
  · subst i
    cases ho:o j
    · have hn:j∉(P (f j)).val.1:=by intro h;have h':=(hA h).2;simp[ho] at h'
      simp[orientOf,ho,hn]
    · have hn:j∉(P (f j)).val.2:=by intro h;have h':=(hB h).2;simp[ho] at h'
      simp[orientOf,ho,hn]
  · have hn1:j∉(P i).val.1:=fun h=>hf (hA h).1
    have hn2:j∉(P i).val.2:=fun h=>hf (hB h).1
    simp[hf,hn1,hn2]

theorem orientOf_type{f:LabelTuple m N}{o:Orient N}(P:FlipPlan f o):sameType f o (orientOf P):=by
  intro i
  rw[orientOf_alice,card_union_of_disjoint,card_sdiff_of_subset (P i).property.1]
  · have hs:=card_le_card (P i).property.1
    rw[←(P i).property.2.2]
    omega
  · exact (slots_disjoint f o i).mono_left sdiff_subset |>.mono_right (P i).property.2.1

def flipEquiv (f:LabelTuple m N) (o:Orient N):
    {p:Orient N // sameType f o p}≃FlipPlan f o where
  toFun:=flipsOf f o
  invFun P:=⟨orientOf P,orientOf_type P⟩
  left_inv:=by
    intro p
    apply Subtype.ext
    funext j
    cases ho:o j <;> cases hp:p.val j <;>
      simp[orientOf,flipsOf,aliceSlots,bobSlots,slots,ho,hp]
  right_inv:=by
    intro P
    funext i
    apply Subtype.ext
    apply Prod.ext
    · ext j
      simp only[flipsOf,orientOf_alice,mem_sdiff,mem_union]
      have hF:j∈(P i).val.1→j∈aliceSlots f o i:=fun h=>(P i).property.1 h
      have hG:j∈(P i).val.2→j∉aliceSlots f o i:=fun h ha=>(disjoint_left.mp (slots_disjoint f o i)) ha ((P i).property.2.1 h)
      tauto
    · ext j
      simp only[flipsOf,orientOf_alice,mem_sdiff,mem_union]
      have hG:j∈(P i).val.2→j∉aliceSlots f o i:=fun h ha=>(disjoint_left.mp (slots_disjoint f o i)) ha ((P i).property.2.1 h)
      tauto

def flipWeight (y:Coeff m) (f:LabelTuple m N) (o p:Orient N):ℝ:=
    ∏j:Fin N,if o j=p j then 1 else y (f j)

theorem flipWeight_eq (y:Coeff m) (f:LabelTuple m N) (o:Orient N) (p:{p:Orient N // sameType f o p}):
    flipWeight y f o p.val=∏i:Fin m,(y i)^(2*((flipsOf f o p i).val.1.card)):=by
  unfold flipWeight
  rw[←Finset.prod_fiberwise (univ:Finset (Fin N)) f]
  apply prod_congr rfl
  intro i _
  let A:Finset (Fin N):=(flipsOf f o p i).val.1
  let B:Finset (Fin N):=(flipsOf f o p i).val.2
  have hf:((univ.filter (fun j:Fin N=>f j=i)).filter (fun j=>o j≠p.val j))=A∪B:=by
    ext j
    simp only[mem_filter,mem_univ,true_and,mem_union,A,B,flipsOf,mem_sdiff,aliceSlots,slots]
    cases ho:o j <;> cases hp:p.val j <;> simp[ho,hp]
  have hprod:(∏j∈(univ:Finset (Fin N)).filter (fun j=>f j=i),if o j=p.val j then 1 else y (f j))=
      ∏j∈A∪B,y i:=by
    rw[←hf,Finset.prod_filter (s:=univ.filter (fun j:Fin N=>f j=i)) (fun j=>o j≠p.val j) (fun _=>y i)]
    apply prod_congr rfl
    intro j hj
    have hlabel: f j=i:=(mem_filter.mp hj).2
    by_cases h:o j=p.val j <;> simp[h,hlabel]
  rw[hprod,prod_const,card_union_of_disjoint]
  · have hc:(A.card)=B.card:=(flipsOf f o p i).property.2.2
    rw[←hc,show A.card+A.card=2*A.card by omega]
  · exact (slots_disjoint f o i).mono ((flipsOf f o p i).property.1) ((flipsOf f o p i).property.2.1)

def flipPolynomial (k l:ℕ) (y:ℝ):ℝ:=
    ∑j∈range (min k l+1),(k.choose j:ℝ)*(l.choose j:ℝ)*y^(2*j)

theorem flipPolynomial_nonneg (k l:ℕ) (y:ℝ) (hy:0≤y):0≤flipPolynomial k l y:=by
  unfold flipPolynomial;exact sum_nonneg fun j _=>by positivity

theorem flipPolynomial_one_le (k l:ℕ) (y:ℝ) (hy:0≤y):1≤flipPolynomial k l y:=by
  unfold flipPolynomial
  have h:=single_le_sum (f:=fun j=>(k.choose j:ℝ)*(l.choose j:ℝ)*y^(2*j))
    (fun j _=>by positivity) (show 0∈range (min k l+1) by simp)
  simpa using h

/-- Exact enumeration of all local balanced flip plans by independently
chosen subsets of a common size. -/
def localFlipEquiv{I:Type}[Fintype I][DecidableEq I] (A B:Finset I):
    LocalFlips A B ≃ Σ j:Fin (min A.card B.card+1),
      ({s:Finset I // s∈powersetCard j.val A}×{s:Finset I // s∈powersetCard j.val B}) where
  toFun p:=
    ⟨⟨p.val.1.card,by
      have hA:=card_le_card p.property.1
      have hB:=card_le_card p.property.2.1
      rw[←p.property.2.2] at hB
      exact Nat.lt_succ_of_le (le_min hA hB)⟩,
      ⟨p.val.1,mem_powersetCard.2 ⟨p.property.1,rfl⟩⟩,
      ⟨p.val.2,mem_powersetCard.2 ⟨p.property.2.1,p.property.2.2.symm⟩⟩⟩
  invFun p:=⟨(p.2.1.val,p.2.2.val),(mem_powersetCard.mp p.2.1.property).1,
    (mem_powersetCard.mp p.2.2.property).1,((mem_powersetCard.mp p.2.1.property).2).trans
      ((mem_powersetCard.mp p.2.2.property).2).symm⟩
  left_inv:=by intro p;apply Subtype.ext;rfl
  right_inv:=by
    rintro ⟨⟨j,hj⟩,⟨A',hA⟩,⟨B',hB⟩⟩
    have h:A'.card=j:=(mem_powersetCard.mp hA).2
    subst j
    rfl

theorem localFlip_sum{I:Type}[Fintype I][DecidableEq I] (A B:Finset I) (y:ℝ):
    ∑p:LocalFlips A B,y^(2*p.val.1.card)=flipPolynomial A.card B.card y:=by
  let e:=localFlipEquiv A B
  calc
    _=∑p:(Σ j:Fin (min A.card B.card+1),
        ({s:Finset I // s∈powersetCard j.val A}×{s:Finset I // s∈powersetCard j.val B})),y^(2*p.1.val):=
      Fintype.sum_equiv e _ _ (fun p=>rfl)
    _=∑j:Fin (min A.card B.card+1),(A.card.choose j.val:ℝ)*(B.card.choose j.val:ℝ)*y^(2*j.val):=by
      rw[Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      simp only[sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,card_powersetCard,nsmul_eq_mul,Nat.cast_mul]
    _=_:=by
      unfold flipPolynomial
      exact Fin.sum_univ_eq_sum_range (fun j=>(A.card.choose j:ℝ)*(B.card.choose j:ℝ)*y^(2*j)) _

def typeRowValue (y:Coeff m) (t:CT m N):ℝ:=
    ∏i:Fin m,flipPolynomial (t.1 i).val (t.2 i).val (y i)

theorem typeRowValue_ge_one (y:Coeff m) (hy:∀i,0≤y i) (t:CT m N):1≤typeRowValue y t:=by
  unfold typeRowValue
  exact Finset.one_le_prod₀ (fun i _=>flipPolynomial_one_le _ _ _ (hy i))

/-- Complete finite row-sum identity on each actual Kraus-label
block and compatible pair of local types. -/
theorem all_flip_sum (y:Coeff m) (f:LabelTuple m N) (o:Orient N):
    ∑p:{p:Orient N // sameType f o p},flipWeight y f o p.val=
      ∏i:Fin m,flipPolynomial (aliceSlots f o i).card (bobSlots f o i).card (y i):=by
  calc
    _=∑P:FlipPlan f o,∏i:Fin m,(y i)^(2*(P i).val.1.card):=
      Fintype.sum_equiv (flipEquiv f o) _ _ (flipWeight_eq y f o)
    _=∏i:Fin m,∑P:LocalFlips (aliceSlots f o i) (bobSlots f o i),(y i)^(2*P.val.1.card):=by
      classical
      exact (Fintype.prod_sum (fun i (P:LocalFlips (aliceSlots f o i) (bobSlots f o i))=>(y i)^(2*P.val.1.card))).symm
    _=_:=by apply prod_congr rfl;intro i _;exact localFlip_sum _ _ _

theorem flipPolynomial_term (k l j:ℕ) (y:ℝ) (hy:0≤y) (hj:j≤min k l):
    (k.choose j:ℝ)*(l.choose j:ℝ)*y^(2*j)≤flipPolynomial k l y:=by
  unfold flipPolynomial
  exact single_le_sum (f:=fun j=>(k.choose j:ℝ)*(l.choose j:ℝ)*y^(2*j)) (fun j _=>by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))

/-- A single choice of all flip counts provides the simultaneous
product lower bound needed for the asymptotic rate. -/
theorem typeRowValue_term (y:Coeff m) (hy:∀i,0≤y i) (t:CT m N) (j:Fin m→ℕ)
    (hj:∀i,j i≤min (t.1 i).val (t.2 i).val):
    (∏i:Fin m,((t.1 i).val.choose (j i):ℝ)*((t.2 i).val.choose (j i):ℝ)*(y i)^(2*j i))≤
      typeRowValue y t:=by
  unfold typeRowValue
  exact prod_le_prod₀ (fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (hy i) _))
    (fun i _=>flipPolynomial_term _ _ _ _ (hy i) (hj i))

#print axioms flipEquiv
#print axioms localFlip_sum
#print axioms all_flip_sum
#print axioms typeRowValue_term
end
end General
end PlatypusPPT
