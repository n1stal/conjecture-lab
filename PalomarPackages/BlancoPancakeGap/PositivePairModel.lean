module

public import NaturalUnsigned

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def PairState (n:ℕ):= {p:Fin n×Fin n // p.1.val< p.2.val}
instance (n:ℕ):Finite (PairState n):=Finite.of_injective Subtype.val Subtype.val_injective
noncomputable instance (n:ℕ):Fintype (PairState n):=Fintype.ofFinite _
noncomputable instance (n:ℕ):DecidableEq (PairState n):=Classical.decEq _

def PairState.a {n:ℕ}(p:PairState n):Fin n:=p.val.1
def PairState.b {n:ℕ}(p:PairState n):Fin n:=p.val.2
theorem pair_lt {n:ℕ}(p:PairState n):p.a.val< p.b.val:=p.property

def mkPair (n a b:ℕ)(hab:a< b)(hbn:b< n):PairState n :=
  ⟨(⟨a,lt_trans hab hbn⟩,⟨b,hbn⟩),hab⟩

theorem pair_ext {n:ℕ}(p q:PairState n)(ha:p.a.val=q.a.val)(hb:p.b.val=q.b.val):p=q:=by
  apply Subtype.ext
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

def pairGap {n:ℕ}(p:PairState n):ℕ:=p.b.val-p.a.val
def pairCross {n:ℕ}(p:PairState n)(k:Fin n):Prop:=p.a.val≤ k.val∧k.val< p.b.val

instance {n:ℕ}(p:PairState n)(k:Fin n):Decidable (pairCross p k):=
  inferInstanceAs (Decidable (p.a.val≤ k.val∧k.val< p.b.val))

def pairFlip {n:ℕ}(p:PairState n)(k:Fin n):PairState n :=
  if h:p.b.val≤ k.val then
    mkPair n (k.val-p.b.val) (k.val-p.a.val) (by have hlt:=pair_lt p;omega) (by have hk:=k.isLt;omega)
  else if h':p.a.val≤ k.val then
    mkPair n (k.val-p.a.val) p.b.val (by omega) p.b.isLt
  else p

theorem pairFlip_both {n:ℕ}(p:PairState n)(k:Fin n)(h:p.b.val≤ k.val):
    (pairFlip p k).a.val=k.val-p.b.val ∧ (pairFlip p k).b.val=k.val-p.a.val:=by
  rw [pairFlip,dite_eq_left h]
  exact ⟨rfl,rfl⟩

theorem pairFlip_cross {n:ℕ}(p:PairState n)(k:Fin n)(h:pairCross p k):
    (pairFlip p k).a.val=k.val-p.a.val ∧ (pairFlip p k).b.val=p.b.val:=by
  rw [pairFlip,dite_eq_right (not_le.mpr h.2),dite_eq_left h.1]
  exact ⟨rfl,rfl⟩

theorem pairFlip_neither {n:ℕ}(p:PairState n)(k:Fin n)(h:k.val< p.a.val):
    pairFlip p k=p:=by
  have h':¬p.b.val≤ k.val:=by have hlt:=pair_lt p;omega
  simp [pairFlip,h',not_le.mpr h]

theorem pairFlip_involutive {n:ℕ}(k:Fin n):Function.Involutive (fun p:PairState n=>pairFlip p k):=by
  intro p
  change pairFlip (pairFlip p k) k=p
  have hlt:=pair_lt p
  by_cases h:p.b.val≤ k.val
  · obtain ⟨ha,hb⟩:=pairFlip_both p k h
    obtain ⟨ha',hb'⟩:=pairFlip_both (pairFlip p k) k (by omega)
    exact pair_ext _ _ (by omega) (by omega)
  · by_cases h':p.a.val≤ k.val
    · obtain ⟨ha,hb⟩:=pairFlip_cross p k ⟨h',by omega⟩
      obtain ⟨ha',hb'⟩:=pairFlip_cross (pairFlip p k) k ⟨by omega,by omega⟩
      exact pair_ext _ _ (by omega) (by omega)
    · rw [pairFlip_neither p k (by omega),pairFlip_neither p k (by omega)]

theorem pairCross_flip {n:ℕ}(p:PairState n)(k:Fin n):
    pairCross (pairFlip p k) k↔pairCross p k:=by
  by_cases h:p.b.val≤ k.val
  · obtain ⟨ha,hb⟩:=pairFlip_both p k h
    unfold pairCross
    omega
  · by_cases h':p.a.val≤ k.val
    · obtain ⟨ha,hb⟩:=pairFlip_cross p k ⟨h',by omega⟩
      unfold pairCross
      omega
    · rw [pairFlip_neither p k (by omega)]

def pairWeight {n:ℕ}(c:ℝ)(p:PairState n)(k:Fin n):ℝ :=
  if pairCross p k then c else 1

theorem pairWeight_flip {n:ℕ}(c:ℝ)(p:PairState n)(k:Fin n):
    pairWeight c (pairFlip p k) k=pairWeight c p k:=by
  simp [pairWeight,pairCross_flip]

theorem pairWeight_nonneg {n:ℕ}(c:ℝ)(hc:0≤ c)(p:PairState n)(k:Fin n):
    0≤ pairWeight c p k:=by unfold pairWeight;split_ifs <;> positivity

def pairNorm {n:ℕ}(v:PairState n→ℝ):ℝ :=∑p,(v p)^2

def pairEnergy {n:ℕ}(c:ℝ)(v:PairState n→ℝ):ℝ :=
  ∑p:PairState n,∑k:Fin n,((v p)^2-pairWeight c p k*v p*v (pairFlip p k))

def crossIndices {n:ℕ}(p:PairState n):Finset (Fin n) :=
  univ.filter (pairCross p)

theorem cross_card {n:ℕ}(p:PairState n):(crossIndices p).card=pairGap p:=by
  have h:=pair_lt p
  unfold pairGap
  have he:↥(crossIndices p) ≃ Fin (p.b.val-p.a.val) := {
    toFun:=fun k=>⟨k.val.val-p.a.val,by
      have hk:pairCross p k.val:=(mem_filter.mp k.property).2
      have hh:=hk.1;have hl:=hk.2;omega⟩
    invFun:=fun j=>⟨⟨p.a.val+ j.val,by have hj:=j.isLt;have hb:=p.b.isLt;omega⟩,
      (show (⟨p.a.val+ j.val,by have hj:=j.isLt;have hb:=p.b.isLt;omega⟩ : Fin n)∈crossIndices p from mem_filter.mpr ⟨mem_univ _,by
        change p.a.val≤ p.a.val+ j.val∧p.a.val+ j.val< p.b.val
        have hj:=j.isLt;omega⟩)⟩
    left_inv:=by
      intro k
      apply Subtype.ext
      apply Fin.ext
      have hk:pairCross p k.val:=(mem_filter.mp k.property).2
      change p.a.val+(k.val.val-p.a.val)=k.val.val
      exact Nat.add_sub_of_le hk.1
    right_inv:=by
      intro j
      apply Fin.ext
      change p.a.val+ j.val-p.a.val=j.val
      omega }
  have hh:=Fintype.card_congr he
  simpa using hh

theorem crossing_potential {n:ℕ}(c:ℝ)(p:PairState n):
    ∑k:Fin n,(1-pairWeight c p k)=(1-c)*(pairGap p:ℝ):=by
  have hh:(fun k:Fin n=>1-pairWeight c p k)=fun k=>if pairCross p k then 1-c else 0:=by
    funext k
    unfold pairWeight
    split_ifs <;> ring
  rw [hh,←sum_filter]
  change (∑k∈crossIndices p,(1-c))=_
  rw [sum_const,nsmul_eq_mul,cross_card,mul_comm]

theorem pair_form_identity {n:ℕ}(c:ℝ)(v:PairState n→ℝ):
    pairEnergy c v=(∑p:PairState n,(1-c)*(pairGap p:ℝ)*(v p)^2)+
      (1/2:ℝ)*∑p:PairState n,∑k:Fin n,pairWeight c p k*(v p-v (pairFlip p k))^2:=by
  have hpres:∑p:PairState n,∑k:Fin n,pairWeight c p k*(v (pairFlip p k))^2=
      ∑p:PairState n,∑k:Fin n,pairWeight c p k*(v p)^2:=by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro k _
    let e:Equiv.Perm (PairState n):=(pairFlip_involutive k).toPerm _
    calc
      _=∑p:PairState n,pairWeight c (e p) k*(v (e p))^2:=by
        apply sum_congr rfl
        intro p _
        rw [show e p=pairFlip p k by rfl,pairWeight_flip]
      _=_:=Equiv.sum_comp e (fun p=>pairWeight c p k*(v p)^2)
  have hrow:(∑p:PairState n,(1-c)*(pairGap p:ℝ)*(v p)^2)=
      ∑p:PairState n,∑k:Fin n,(1-pairWeight c p k)*(v p)^2:=by
    apply sum_congr rfl
    intro p _
    rw [←sum_mul,crossing_potential]
  rw [hrow]
  unfold pairEnergy
  have hh:∑p:PairState n,∑k:Fin n,pairWeight c p k*(v p-v (pairFlip p k))^2=
      (∑p:PairState n,∑k:Fin n,pairWeight c p k*(v p)^2)+
      (∑p:PairState n,∑k:Fin n,pairWeight c p k*(v (pairFlip p k))^2)-
      2*(∑p:PairState n,∑k:Fin n,pairWeight c p k*v p*v (pairFlip p k)):=by
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hh,hpres]
  simp_rw [sub_mul,sum_sub_distrib,one_mul]
  ring

#print axioms pair_form_identity
end
end Pancake
