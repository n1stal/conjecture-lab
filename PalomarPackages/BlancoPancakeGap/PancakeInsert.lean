module

public import PancakeDelete

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
noncomputable section
variable {n m : ℕ}

def insertPos (p : Equiv.Perm (Fin n)) (y d : Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) where
  toFun x := if h : x=y then d else skip d (p (unskip y x h))
  invFun z := if h : z=d then y else skip y (p.symm (unskip d z h))
  left_inv x := by
    by_cases h : x=y
    · subst x
      simp
    · simp only [h,dite_false]
      rw [dite_eq_right (skip_ne _ _),unskip_skip,p.symm_apply_apply,skip_unskip]
  right_inv z := by
    by_cases h : z=d
    · subst z
      simp
    · simp only [h,dite_false]
      rw [dite_eq_right (skip_ne _ _),unskip_skip,p.apply_symm_apply,skip_unskip]

@[simp] theorem insertPos_center (p : Equiv.Perm (Fin n)) (y d : Fin (n+1)) :
    insertPos p y d y=d := by simp [insertPos]

@[simp] theorem insertPos_skip (p : Equiv.Perm (Fin n)) (y d : Fin (n+1)) (i : Fin n) :
    insertPos p y d (skip y i)=skip d (p i) := by
  unfold insertPos
  simp [skip_ne,unskip_skip]

def insertDeck (g : Deck m n) (y d : Fin (n+1)) (e : ZMod m) : Deck m (n+1) where
  pos := insertPos g.pos y d
  color x := if h : x=y then e else g.color (unskip y x h)

@[simp] theorem insertDeck_pos_center (g : Deck m n) (y d : Fin (n+1)) (e : ZMod m) :
    (insertDeck g y d e).pos y=d := insertPos_center _ _ _

@[simp] theorem insertDeck_pos_skip (g : Deck m n) (y d : Fin (n+1)) (e : ZMod m) (i : Fin n) :
    (insertDeck g y d e).pos (skip y i)=skip d (g.pos i) := insertPos_skip _ _ _ _

@[simp] theorem insertDeck_color_center (g : Deck m n) (y d : Fin (n+1)) (e : ZMod m) :
    (insertDeck g y d e).color y=e := by simp [insertDeck]

@[simp] theorem insertDeck_color_skip (g : Deck m n) (y d : Fin (n+1)) (e : ZMod m) (i : Fin n) :
    (insertDeck g y d e).color (skip y i)=g.color i := by
  simp [insertDeck,skip_ne]

@[simp] theorem delete_insertDeck (g : Deck m n) (y d : Fin (n+1)) (e : ZMod m) :
    deleteDeck (insertDeck g y d e) y=g := by
  apply Deck.ext
  · ext i
    apply congrArg Fin.val
    apply skip_injective d
    change skip d (deletePos (insertDeck g y d e).pos y i)=skip d (g.pos i)
    have hh := deletePos_apply (insertDeck g y d e).pos y i
    simpa using hh
  · funext i
    exact insertDeck_color_skip g y d e i

@[simp] theorem insert_deleteDeck (g : Deck m (n+1)) (y : Fin (n+1)) :
    insertDeck (deleteDeck g y) y (g.pos y) (g.color y) = g := by
  apply Deck.ext
  · ext x
    by_cases hx : x=y
    · subst x
      simp
    · obtain ⟨i,hi⟩ : ∃ i : Fin n, skip y i=x := ⟨unskip y x hx,skip_unskip y x hx⟩
      rw [← hi,insertDeck_pos_skip]
      exact congrArg Fin.val (deletePos_apply g.pos y i)
  · funext x
    by_cases hx : x=y
    · subst x
      simp
    · obtain ⟨i,hi⟩ : ∃ i : Fin n, skip y i=x := ⟨unskip y x hx,skip_unskip y x hx⟩
      rw [← hi,insertDeck_color_skip]
      rfl

/-- Every original cut except the unique between-merged-labels cut is in
bijection with compressed prefix lengths. Here d is either endpoint b,b+1
of the merged pair, or b=d for the final sentinel deletion. -/
theorem compressedCut_eq_unskip (k d b : Fin (n+1)) (hdb : d.val=b.val ∨ d.val=b.val+1)
    (hk : k≠b) : ∃ h : 0<k.val ∨ k.val<d.val,
      compressedCut k d h = unskip b k hk := by
  have hn : k.val≠b.val := fun he => hk (Fin.ext he)
  have hh : 0<k.val ∨ k.val<d.val := by omega
  refine ⟨hh,?_⟩
  apply Fin.ext
  rw [compressedCut_val,unskip_val]
  split_ifs <;> omega

end
end Pancake
