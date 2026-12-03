module
public import ExcessSolution
public import RankPacked
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
@[expose] public section
namespace OrdinaryExcess
open InfiniteEquality ExcessSharp
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
abbrev A0:=X 0
abbrev B0:=Y 0
abbrev L0:=C 0
abbrev I:=Fin 15
abbrev J:=Fin 76
def decodeTag(t:Fin 64):T:=![⟨t.val/16,by have h:=t.isLt;omega⟩,⟨t.val/4%4,by omega⟩,⟨t.val%4,by omega⟩]
theorem code_decode:∀t:Fin 64,code (decodeTag t)=t:=by decide +kernel
theorem decode_code:∀t:T,decodeTag (code t)=t:=by decide +kernel
def tagEquiv:T≃Fin 64:=⟨code,decodeTag,decode_code,code_decode⟩
def ax:A0≃I:=finSumFinEquiv
def byx:B0≃J:=(Equiv.sumCongr (Equiv.refl L0) tagEquiv).trans finSumFinEquiv
instance (i j:L0):Decidable (goes i j):=by unfold goes;infer_instance
instance (p:P)(j:L0):Decidable (allowed p j):=by unfold allowed;infer_instance
instance (i:L0)(t:T):Decidable (inTag t i):=by unfold inTag;infer_instance
def wComp:A0×B0→ℤ
  | (Sum.inl i,Sum.inl j)=>if i=j then 1 else if goes i j then -1 else 0
  | (Sum.inr p,Sum.inl j)=>if allowed p j then 0 else -1
  | (Sum.inl i,Sum.inr t)=>if inTag t i then 0 else -1
  | (Sum.inr _,Sum.inr _)=>-1
theorem wComp_eq (p:A0×B0):wComp p=w 0 p:=by
  classical
  rcases p with ⟨x,y⟩;cases x <;>cases y <;>simp only[wComp,w_aa,w_ab,w_ea,w_eb]
  all_goals split_ifs
  all_goals simp_all
def posMask(i:I):Nat:=![1,2,4,8,16,32,64,128,256,512,1024,2048,0,0,0] i
def negMask(i:I):Nat:=![75557863725914054987770,75557863708322405810172,75556710822001902616569,1152921504606846960,75540569639458403454944,75281158342619603992512,71130577593198812594048,4721285602466150219520,70520672810853368524288,65483481895792413629440,55409100065670503839744,35260336405426684260352,75557863725914323419120,75557863725914323418895,75557863725914323415295] i
theorem mask_pos : ∀i:I,∀j:J,(posMask i).testBit j.val=decide (wComp (ax.symm i,byx.symm j)=1):=by decide +kernel
theorem mask_neg : ∀i:I,∀j:J,(negMask i).testBit j.val=decide (wComp (ax.symm i,byx.symm j)= -1):=by decide +kernel
structure Planes where
  p0:Nat
  p1:Nat
  p2:Nat
  p3:Nat
  deriving DecidableEq
structure Word where
  a:Planes
  b:Planes
  deriving DecidableEq
def rawAt(p:Planes)(i:Nat):Nat:=
  (if p.p0.testBit i then 1 else 0)+(if p.p1.testBit i then 2 else 0)+
  (if p.p2.testBit i then 4 else 0)+(if p.p3.testBit i then 8 else 0)
def labelAt(p:Planes)(i:Nat):L0:=⟨rawAt p i%12,by omega⟩
def left (q:Word)(x:A0):L0:=labelAt q.a (ax x).val
def right (q:Word)(y:B0):L0:=labelAt q.b (byx y).val
def allJ:Nat:=2^76-1
theorem allJ_bit : ∀j:J,allJ.testBit j.val=true:=by decide +kernel
def choosePlane(b:Nat)(test:Bool):Nat:=if test then b else b^^^allJ
def eqMask(p:Planes)(c:L0):Nat:=
  choosePlane p.p0 (c.val.testBit 0)&&&choosePlane p.p1 (c.val.testBit 1)&&&
  choosePlane p.p2 (c.val.testBit 2)&&&choosePlane p.p3 (c.val.testBit 3)
theorem choosePlane_bit (b:Nat)(t:Bool)(j:J):
    (choosePlane b t).testBit j.val=(b.testBit j.val==t):=by
  cases t <;>simp[choosePlane,Nat.testBit_xor,allJ_bit]
theorem eqMask_bit(p:Planes)(c:L0)(j:J)(valid:rawAt p j.val < 12):
    (eqMask p c).testBit j.val=decide (labelAt p j.val=c):=by
  simp only[eqMask,Nat.testBit_and,choosePlane_bit,labelAt,Fin.ext_iff,Nat.mod_eq_of_lt valid]
  unfold rawAt at *
  generalize p.p0.testBit j.val=u at *
  generalize p.p1.testBit j.val=v at *
  generalize p.p2.testBit j.val=s at *
  generalize p.p3.testBit j.val=t at *
  fin_cases c <;>cases u <;>cases v <;>cases s <;>cases t <;>decide
def badMask(q:Word)(i:I):Nat:=
  let m:=eqMask q.b (labelAt q.a i.val)
  (posMask i&&&(m^^^allJ))||| (negMask i&&&m)
def WordCheck(q:Word)(e:I×J):Prop:=
  (∀i:I,rawAt q.a i.val < 12)∧(∀j:J,rawAt q.b j.val < 12)∧
  ∀i:I,badMask q i=(if i=e.1 then 2^e.2.val else 0)
instance (q:Word)(e:I×J):Decidable (WordCheck q e):=by unfold WordCheck;infer_instance
theorem bad_bit(q:Word)(i:I)(j:J)(valid:rawAt q.b j.val < 12):
    (badMask q i).testBit j.val=true↔¬pass (w 0) (left q) (right q) (ax.symm i,byx.symm j):=by
  classical
  simp only[badMask,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,allJ_bit,mask_pos,mask_neg,eqMask_bit _ _ _ valid,wComp_eq]
  simp only[pass,left,right,Equiv.apply_symm_apply]
  rcases w_signed 0 (ax.symm i,byx.symm j) with h|h|h <;>by_cases e:labelAt q.a i.val=labelAt q.b j.val <;>simp[h,e,eq_comm]
theorem word_tight(q:Word)(e:I×J)(H:WordCheck q e):loss (w 0) (left q) (right q)=1:=by
  classical
  apply only_fail _ _ _ (ax.symm e.1,byx.symm e.2)
  · apply (bad_bit q e.1 e.2 (H.2.1 e.2)).mp
    rw[H.2.2 e.1]
    simp[Nat.testBit_two_pow]
  · rintro ⟨x,y⟩ ne
    by_contra fail
    let i:=ax x;let j:=byx y
    have hf:¬pass (w 0) (left q) (right q) (ax.symm i,byx.symm j):=by simpa[i,j] using fail
    have hb:=(bad_bit q i j (H.2.1 j)).mpr hf
    rw[H.2.2 i] at hb
    by_cases h:i=e.1
    · have hj:j≠e.2:=by
        intro z;apply ne
        exact Prod.ext (by simpa[i] using congrArg ax.symm h) (by simpa[j] using congrArg byx.symm z)
      simp[Nat.testBit_two_pow,h] at hb
      exact hj (Fin.ext hb.symm)
    · simp[h] at hb
#print axioms word_tight
end OrdinaryExcess
