module

public import PancakeBonds

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
open scoped BigOperators
noncomputable section
variable {n m : ℕ}

/-- Increasing bijection on finite positions avoiding one hole. -/
def skip (d : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  ⟨if i.val < d.val then i.val else i.val+1, by
    have := i.isLt
    split <;> omega⟩

@[simp] theorem skip_val (d : Fin (n+1)) (i : Fin n) :
    (skip d i).val = if i.val<d.val then i.val else i.val+1 := rfl

theorem skip_ne (d : Fin (n+1)) (i : Fin n) : skip d i ≠ d := by
  intro h
  have hh := congrArg Fin.val h
  rw [skip_val] at hh
  split_ifs at hh <;> omega

def unskip (d : Fin (n+1)) (p : Fin (n+1)) (h : p≠d) : Fin n :=
  ⟨if p.val<d.val then p.val else p.val-1, by
    have hp := p.isLt
    have hd := d.isLt
    have hne : p.val ≠ d.val := fun he => h (Fin.ext he)
    split <;> omega⟩

@[simp] theorem unskip_val (d p : Fin (n+1)) (h : p≠d) :
    (unskip d p h).val = if p.val<d.val then p.val else p.val-1 := rfl

@[simp] theorem unskip_skip (d : Fin (n+1)) (i : Fin n) :
    unskip d (skip d i) (skip_ne d i)=i := by
  apply Fin.ext
  rw [unskip_val,skip_val]
  split_ifs <;> omega

@[simp] theorem skip_unskip (d p : Fin (n+1)) (h : p≠d) :
    skip d (unskip d p h)=p := by
  apply Fin.ext
  rw [skip_val,unskip_val]
  have hne : p.val≠d.val := fun he => h (Fin.ext he)
  split_ifs <;> omega

def skipEquiv (d : Fin (n+1)) : Fin n ≃ {p : Fin (n+1) // p≠d} where
  toFun i := ⟨skip d i,skip_ne d i⟩
  invFun p := unskip d p p.2
  left_inv i := unskip_skip d i
  right_inv p := Subtype.ext (skip_unskip d p p.2)

def deletePos (p : Equiv.Perm (Fin (n+1))) (y : Fin (n+1)) : Equiv.Perm (Fin n) :=
  (skipEquiv y).trans (({
    toFun := fun x : {j : Fin (n+1) // j≠y} => ⟨p x,fun he => x.2 (p.injective he)⟩
    invFun := fun z : {j : Fin (n+1) // j≠p y} =>
      ⟨p.symm z,fun he => z.2 (calc
        z.val = p (p.symm z.val) := (p.apply_symm_apply _).symm
        _ = p y := congrArg p he)⟩
    left_inv := fun x => Subtype.ext (p.symm_apply_apply x)
    right_inv := fun z => Subtype.ext (p.apply_symm_apply z)
  } : {j : Fin (n+1) // j≠y} ≃ {j : Fin (n+1) // j≠p y}).trans (skipEquiv (p y)).symm)

theorem deletePos_apply (p : Equiv.Perm (Fin (n+1))) (y : Fin (n+1)) (i : Fin n) :
    skip (p y) (deletePos p y i)=p (skip y i) := by
  unfold deletePos
  simp [skipEquiv]

def deleteDeck (g : Deck m (n+1)) (y : Fin (n+1)) : Deck m n where
  pos := deletePos g.pos y
  color i := g.color (skip y i)

/-- Delete one letter, shortening any prefix that touches it. The hypothesis
excludes deleting the only letter of a length-one flipped prefix. -/
def compressedCut (k d : Fin (n+1)) (h : 0<k.val ∨ k.val<d.val) : Fin n :=
  ⟨if d.val≤k.val then k.val-1 else k.val, by
    have hk := k.isLt
    have hd := d.isLt
    split <;> omega⟩

@[simp] theorem compressedCut_val (k d : Fin (n+1)) (h) :
    (compressedCut k d h).val = if d.val≤k.val then k.val-1 else k.val := rfl

theorem compressedTouched (k d : Fin (n+1)) (h) (i : Fin n) :
    (skip d i).val ≤ k.val ↔ i.val ≤ (compressedCut k d h).val := by
  rw [skip_val,compressedCut_val]
  split_ifs <;> omega

theorem skip_reflect (k d : Fin (n+1)) (h) (i : Fin n) :
    skip (reverseAt k d) (reverseAt (compressedCut k d h) i) =
      reverseAt k (skip d i) := by
  apply Fin.ext
  simp only [skip_val,compressedCut_val,reverseAt,Fin.val_mk]
  split_ifs <;> omega


theorem skip_injective (d : Fin (n+1)) : Function.Injective (skip d) := by
  intro i j h
  have hi := (skipEquiv d).injective (Subtype.ext h)
  exact hi

theorem deleteDeck_flip (g : Deck m (n+1)) (y k : Fin (n+1)) (e : ZMod m)
    (h : 0<k.val ∨ k.val<(g.pos y).val) :
    deleteDeck (g.flip k e) y =
      (deleteDeck g y).flip (compressedCut k (g.pos y) h) e := by
  apply Deck.ext
  · ext i
    have hh : (deleteDeck (g.flip k e) y).pos i =
        ((deleteDeck g y).flip (compressedCut k (g.pos y) h) e).pos i := by
      apply skip_injective (reverseAt k (g.pos y))
      change skip (reverseAt k (g.pos y)) (deletePos (g.flip k e).pos y i) =
        skip (reverseAt k (g.pos y)) (reverseAt (compressedCut k (g.pos y) h) (deletePos g.pos y i))
      rw [skip_reflect,deletePos_apply]
      have hleft : skip (reverseAt k (g.pos y)) (deletePos (g.flip k e).pos y i) =
          (g.flip k e).pos (skip y i) := by
        change skip ((g.flip k e).pos y) (deletePos (g.flip k e).pos y i) = _
        exact deletePos_apply _ _ _
      rw [hleft,Deck.flip_pos]
    exact congrArg Fin.val hh
  · funext i
    change g.color (skip y i) + (if (g.pos (skip y i)).val ≤ k.val then e else 0) =
      g.color (skip y i) + (if (deletePos g.pos y i).val ≤ (compressedCut k (g.pos y) h).val then e else 0)
    have ht : (g.pos (skip y i)).val ≤ k.val ↔ (deletePos g.pos y i).val ≤ (compressedCut k (g.pos y) h).val := by
      rw [← deletePos_apply g.pos y i]
      exact compressedTouched k (g.pos y) h _
    by_cases hu : (g.pos (skip y i)).val ≤ k.val
    · rw [ite_eq_left hu, ite_eq_left (ht.mp hu)]
    · rw [ite_eq_right hu, ite_eq_right (fun hv => hu (ht.mpr hv))]

end
end Pancake
