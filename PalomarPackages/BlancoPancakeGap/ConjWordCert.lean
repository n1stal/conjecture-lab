module

public import ThinPatterns
public import PackedCheck

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section

def negDigit (d:Fin 5):Fin 5:=Fin.ofNat 5 (5-d.val)
def conjWord (w:List (Fin 5)):List (Fin 5):=w.map negDigit

theorem negDigit_involutive:Function.Involutive negDigit:=by
  have h:∀d:Fin 5,negDigit (negDigit d)=d:=by decide
  exact h

theorem negDigit_val (d:Fin 5):((negDigit d).val:ZMod 5)=-(d.val:ZMod 5):=by
  have h:∀d:Fin 5,((negDigit d).val:ZMod 5)=-(d.val:ZMod 5):=by decide
  exact h d

@[simp] theorem conjWord_invol (w:List (Fin 5)):conjWord (conjWord w)=w:=by
  unfold conjWord
  rw[List.map_map]
  have he:negDigit ∘ negDigit=id:=funext negDigit_involutive
  simp[he]

theorem conjWord_flip (k:ℕ) (w:List (Fin 5)):
    conjWord (flipA k w)=flipA k (conjWord w):=by
  simp[conjWord,flipA,List.map_append,List.map_reverse,List.map_take,List.map_drop]

theorem conjSum_zmod (w:List (Fin 5)):
    (((conjWord w).map Fin.val).sum:ZMod 5)=-((w.map Fin.val).sum:ZMod 5):=by
  induction w with
  |nil=>simp[conjWord]
  |cons d w ih=>
    simp only[conjWord,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw[negDigit_val,ih,neg_add]

theorem weight_conj (k:ℕ) (w:List (Fin 5)):
    weightA (prefixA k (conjWord w))=weightA (prefixA k w):=by
  have h0:(conjWord w).take k=conjWord (w.take k):=by simp[conjWord,List.map_take]
  unfold prefixA
  rw[h0]
  let z:ZMod 5:=((w.take k).map Fin.val).sum
  have hh:weightA (-z).val=weightA z.val:=by
    have h:∀z:ZMod 5,weightA (-z).val=weightA z.val:=by decide
    exact h z
  have hz:(((conjWord (w.take k)).map Fin.val).sum:ZMod 5)=-z:=conjSum_zmod _
  have he:=congrArg ZMod.val hz
  change ((conjWord (w.take k)).map Fin.val).sum %5 = (-z).val at he
  rw[he,hh]
  rfl

theorem conj_cert_correct {m t:ℕ} (pool pool':List (Fin 5)) (hp:(conjWord pool').Perm pool)
    (val:List (Fin 5)→ℕ)
    (hcheck:∀w,w.length=m→w.Perm pool→0<val w∧
      ((List.range m).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum≤(m*100000000-t)*val w)
    (w:List (Fin 5)) (hw:w.length=m)(hwp:w.Perm pool'):
    0<val (conjWord w) ∧
      ((List.range m).map fun k=>weightA (prefixA (k+1) w)*val (conjWord (flipA (k+1) w))).sum
        ≤(m*100000000-t)*val (conjWord w):=by
  have hlen:(conjWord w).length=m:=by simp[conjWord,hw]
  have hperm:(conjWord w).Perm pool:=(hwp.map negDigit).trans hp
  have hh:=hcheck _ hlen hperm
  simp_rw[←conjWord_flip,weight_conj] at hh
  exact hh

end
end Pancake
