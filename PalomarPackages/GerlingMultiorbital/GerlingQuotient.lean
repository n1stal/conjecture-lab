module
public import GerlingCount
public import Mathlib.Logic.Equiv.Basic
@[expose] public section
namespace Gerling
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def swap01:Equiv.Perm (Fin 8):=Equiv.swap 0 1
def collapse (i:Fin 8):Fin 7:=if i.val<2 then 0 else ⟨i.val-1,by omega⟩
def representative (j:Fin 7):Fin 8:=if j.val=0 then 0 else ⟨j.val+1,by omega⟩

theorem collapse_swap (i:Fin 8):collapse (swap01 i)=collapse i := by decide +revert
theorem collapse_representative (j:Fin 7):collapse (representative j)=j := by decide +revert
theorem representative_collapse (i:Fin 8):representative (collapse i)=i∨representative (collapse i)=swap01 i := by decide +revert
theorem swap01_involutive : Function.Involutive swap01 := by intro i;exact Equiv.swap_apply_self _ _ _
theorem swap01_nontrivial : swap01≠Equiv.refl (Fin 8) := by
  intro h
  have hh:=congrArg (fun e:Equiv.Perm (Fin 8)=>e 0) h
  exact (show swap01 0≠(Equiv.refl (Fin 8)) 0 by decide) hh

def QuotientExact (G:Graph 8)(Q:Graph 7):Prop :=
  ∀ a b:Fin 7,Q a b=true↔∃i j:Fin 8,collapse i=a∧collapse j=b∧G i j=true

theorem fixed_representative {G:Graph 8}{y z:ℕ}(f:FixedColourings G swap01 y z)(i:Fin 8):
    f.val.val (representative (collapse i))=f.val.val i := by
  rcases representative_collapse i with h|h
  · rw [h]
  · rw [h,f.property]

def fixedToQuotient (G:Graph 8)(Q:Graph 7)(hq:QuotientExact G Q)(y z:ℕ)
    (f:FixedColourings G swap01 y z):Colourings Q y z :=
  ⟨fun j=>f.val.val (representative j),by
    intro a b hab c h
    obtain ⟨i,j,hi,hj,hij⟩:=(hq a b).mp hab
    have h1:=fixed_representative f i
    have h2:=fixed_representative f j
    rw [hi] at h1
    rw [hj] at h2
    exact f.val.property i j hij c ⟨h1.symm.trans h.1,h2.symm.trans h.2⟩⟩

def quotientToFixed (G:Graph 8)(Q:Graph 7)(hq:QuotientExact G Q)(y z:ℕ)
    (f:Colourings Q y z):FixedColourings G swap01 y z :=
  ⟨⟨fun i=>f.val (collapse i),by
    intro i j hij c h
    exact f.property (collapse i) (collapse j) ((hq _ _).mpr ⟨i,j,rfl,rfl,hij⟩) c h⟩,by
    intro i
    change f.val (collapse (swap01 i))=f.val (collapse i)
    rw [collapse_swap]⟩

def fixedQuotientEquiv (G:Graph 8)(Q:Graph 7)(hq:QuotientExact G Q)(y z:ℕ):
    FixedColourings G swap01 y z ≃ Colourings Q y z where
  toFun:=fixedToQuotient G Q hq y z
  invFun:=quotientToFixed G Q hq y z
  left_inv:=by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact fixed_representative f i
  right_inv:=by
    intro f
    apply Subtype.ext
    funext i
    change f.val (collapse (representative i))=f.val i
    rw [collapse_representative]

theorem fixed_count_quotient (G:Graph 8)(Q:Graph 7)(hq:QuotientExact G Q)(y z:ℕ):
    fixedCount G swap01 y z=colourCount Q y z :=
  Nat.card_congr (fixedQuotientEquiv G Q hq y z)
end
end Gerling
