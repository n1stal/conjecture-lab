module
public import ParityPermutation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators
namespace ExpectedPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section Fibers
variable {I:Type} [Fintype I] [DecidableEq I] {k:ℕ}

abbrev AggregateFiber (I:Type) [Fintype I] (k:ℕ)(z:Bits k) :=
  {u:I→Bits k // aggregate u=z}

/-- Every aggregate fiber is translated bijectively to every other via
one fixed block. Thus XORs of uniformly random independent blocks are
exactly uniform, even though there can be arbitrarily many blocks. -/
def aggregateFiberEquiv (i:I)(u v:Bits k) :
    AggregateFiber I k u ≃ AggregateFiber I k v where
  toFun a := ⟨toggle i (u+v) a.1,by
    rw [aggregate_toggle,a.property,←add_assoc,bits_self,zero_add]⟩
  invFun a := ⟨toggle i (u+v) a.1,by
    rw [aggregate_toggle,a.property]
    calc v+(u+v)=u+(v+v) := by ac_rfl
         _=u := by rw [bits_self,add_zero]⟩
  left_inv a := Subtype.ext (toggle_twice _ _ _)
  right_inv a := Subtype.ext (toggle_twice _ _ _)

lemma aggregateFiber_card (i:I)(u v:Bits k) :
    Fintype.card (AggregateFiber I k u)=Fintype.card (AggregateFiber I k v) :=
  Fintype.card_congr (aggregateFiberEquiv i u v)

def fiberSize (I:Type) [Fintype I] [DecidableEq I] (k:ℕ) : ℕ :=
  Fintype.card (AggregateFiber I k 0)

lemma fiberSize_pos (I:Type) [Fintype I] [DecidableEq I] (k:ℕ) :
    0<fiberSize I k := by
  letI : Nonempty (AggregateFiber I k 0) := ⟨⟨0,by simp [aggregate]⟩⟩
  exact Fintype.card_pos

lemma aggregate_total_card (i:I) :
    Fintype.card (I→Bits k)=2^k*fiberSize I k := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv
    (aggregate (I:=I) (k:=k)))
  change Fintype.card (Σ z:Bits k, AggregateFiber I k z)=_ at h
  rw [Fintype.card_sigma] at h
  have hc (z:Bits k) : Fintype.card (AggregateFiber I k z)=fiberSize I k :=
    aggregateFiber_card i z 0
  simp_rw [hc] at h
  simpa [Finset.sum_const,nsmul_eq_mul,bits_card] using h.symm

end Fibers

section Two
variable {X Y:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {k:ℕ}

abbrev PairFiber (X Y:Type) [Fintype X] [Fintype Y] (k:ℕ)(u v:Bits k) :=
  {a:Transcript X Y k // aggregate a.1=u ∧ aggregate a.2=v}

def pairFiberEquiv (u v:Bits k) :
    PairFiber X Y k u v ≃ AggregateFiber X k u × AggregateFiber Y k v where
  toFun a := (⟨a.1.1,a.property.1⟩,⟨a.1.2,a.property.2⟩)
  invFun a := ⟨(a.1.1,a.2.1),⟨a.1.property,a.2.property⟩⟩
  left_inv a := by cases a; rfl
  right_inv a := by rcases a with ⟨⟨a,ha⟩,⟨b,hb⟩⟩; rfl

theorem pairFiber_card (x:X)(y:Y)(u v:Bits k) :
    Fintype.card (PairFiber X Y k u v)=fiberSize X k*fiberSize Y k := by
  rw [Fintype.card_congr (pairFiberEquiv (X:=X) (Y:=Y) u v),
    Fintype.card_prod]
  exact congrArg₂ (·*·) (aggregateFiber_card x u 0) (aggregateFiber_card y v 0)

theorem transcript_card_fibers (x:X)(y:Y) :
    Fintype.card (Transcript X Y k)=(2^k)^2*(fiberSize X k*fiberSize Y k) := by
  rw [Fintype.card_prod,aggregate_total_card (k:=k) x,
    aggregate_total_card (k:=k) y]
  ring

theorem transcript_card (X Y:Type) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (k:ℕ) :
    Fintype.card (Transcript X Y k)=2^(k*(Fintype.card X+Fintype.card Y)) := by
  simp only [Transcript,Fintype.card_prod,Fintype.card_fun,bits_card,ZMod.card,Fintype.card_fin,←pow_mul]
  rw [←pow_add,←Nat.mul_add]

lemma transcript_uniform_eq (X Y:Type) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (k:ℕ) :
    1/(Fintype.card (Transcript X Y k):ℝ) =
      (1/2:ℝ)^(k*(Fintype.card X+Fintype.card Y)) := by
  rw [transcript_card,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]

private lemma indicator_const_sum {T:Type} [Fintype T]
    (q:T→Prop) [DecidablePred q] (c:ℝ) :
    (∑ t:T,if q t then c else 0)=(Fintype.card {t:T // q t}:ℝ)*c := by
  rw [←Finset.sum_filter]
  simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]

/-- Exact joint uniform distribution of the two independent aggregate
words, derived from uniform full raw labelled transcript counting. -/
theorem aggregate_pair_mass (x:X)(y:Y)(u v:Bits k) :
    (∑ α:Transcript X Y k,
      if aggregate α.1=u ∧ aggregate α.2=v then
        1/(Fintype.card (Transcript X Y k):ℝ) else 0)
      = 1/(2:ℝ)^(2*k) := by
  classical
  rw [indicator_const_sum,pairFiber_card x y u v,transcript_card_fibers (k:=k) x y]
  push_cast
  rw [show (2:ℝ)^(2*k)=((2:ℝ)^k)^2 by rw [Nat.mul_comm 2 k,pow_mul]]
  have hx : (fiberSize X k:ℝ)≠0 := Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (fiberSize_pos X k))
  have hy : (fiberSize Y k:ℝ)≠0 := Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (fiberSize_pos Y k))
  field_simp [hx,hy] <;> ring

end Two

section Probabilities
variable {X Y A:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [Fintype A] [DecidableEq A] {k:ℕ} (P:Data X Y A k)

theorem rawAlice_uniform (x:X)(y:Y)(α:Transcript X Y k) :
    (∑ β:Transcript X Y k,rawProb P x y α β)
      =1/(Fintype.card (Transcript X Y k):ℝ) := by
  classical
  simp_rw [rawProb_formula]
  rw [Finset.sum_eq_single (forward P x y α)]
  · rw [ite_eq_left rfl]
    exact (transcript_uniform_eq X Y k).symm
  · intro b hb hne; simp [hne]
  · simp

theorem rawBob_uniform (x:X)(y:Y)(β:Transcript X Y k) :
    (∑ α:Transcript X Y k,rawProb P x y α β)
      =1/(Fintype.card (Transcript X Y k):ℝ) := by
  classical
  simp_rw [rawProb_formula]
  have hiff (α:Transcript X Y k) :
      β=forward P x y α ↔ α=backward P x y β := by
    constructor
    · intro h
      rw [h,backward_forward]
    · intro h
      rw [h,forward_backward]
  simp_rw [hiff]
  rw [Finset.sum_eq_single (backward P x y β)]
  · rw [ite_eq_left rfl]
    exact (transcript_uniform_eq X Y k).symm
  · intro a ha hne; simp [hne]
  · simp

local instance successDecidable (α:Transcript X Y k) : Decidable (aliceSuccess P α) :=
  Classical.propDecidable _

/-- Successful output mass computed using the actual full product
joint PR law (rather than assuming independent aggregate outputs). -/
def successMass (x:X)(y:Y)(a b:A) : ℝ :=
  ∑ α:Transcript X Y k,∑ β:Transcript X Y k,
    if aliceSuccess P α ∧ aliceOut P α=a ∧ bobOut P β=b
    then rawProb P x y α β else 0

theorem successMass_forward (x:X)(y:Y)(a b:A) :
    successMass P x y a b =
      ∑ α:Transcript X Y k,
        if aliceSuccess P α ∧ aliceOut P α=a ∧
            bobOut P (forward P x y α)=b
        then 1/(Fintype.card (Transcript X Y k):ℝ) else 0 := by
  classical
  unfold successMass
  apply Finset.sum_congr rfl
  intro α hα
  rw [Finset.sum_eq_single (forward P x y α)]
  · rw [rawProb_formula,ite_eq_left rfl,←transcript_uniform_eq]
  · intro β hβ hne
    rw [rawProb_formula]
    simp [hne]
  · simp

theorem successMass_formula (x:X)(y:Y)(a b:A) :
    successMass P x y a b =
      if b=P.perm x y a then 1/(2:ℝ)^(2*k) else 0 := by
  classical
  rw [successMass_forward]
  by_cases hb:b=P.perm x y a
  · rw [ite_eq_left hb]
    have hiff (α:Transcript X Y k) :
        (aliceSuccess P α ∧ aliceOut P α=a ∧
          bobOut P (forward P x y α)=b) ↔
          aggregate α.1=P.encode a ∧ aggregate α.2=0 := by
      constructor
      · intro h
        exact (good_label_iff P x y α a).mp ⟨h.1,h.2.1⟩
      · intro h
        obtain ⟨hs,ha⟩ := (good_label_iff P x y α a).mpr h
        refine ⟨hs,ha,?_⟩
        rw [success_output P x y α hs,ha,←hb]
    simp_rw [hiff]
    exact aggregate_pair_mass x y _ _
  · rw [ite_eq_right hb]
    apply Finset.sum_eq_zero
    intro α hα
    have hnot : ¬(aliceSuccess P α ∧ aliceOut P α=a ∧
          bobOut P (forward P x y α)=b) := by
      rintro ⟨hs,ha,hb'⟩
      apply hb
      rw [←hb',success_output P x y α hs,ha]
    simp [hnot]

def successProbability : ℝ := (Fintype.card A:ℝ)/(2:ℝ)^(2*k)

theorem successProbability_formula (x:X)(y:Y) :
    (∑ a:A,∑ b:A,successMass P x y a b)=successProbability (A:=A) (k:=k) := by
  simp_rw [successMass_formula]
  have hr (a:A) : (∑ b:A,if b=P.perm x y a then 1/(2:ℝ)^(2*k) else 0)
      =1/(2:ℝ)^(2*k) := by simp
  simp_rw [hr]
  simp [successProbability,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

end Probabilities

#print axioms aggregate_pair_mass
#print axioms rawAlice_uniform
#print axioms rawBob_uniform
#print axioms successMass_formula
#print axioms successProbability_formula
end ExpectedPR

