module

public import PancakeOneCharge
public import Mathlib.Data.ZMod.Basic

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
open Finset
noncomputable section
variable {n : ℕ}

/-- Each signed label has two ends; none is the distinguished bottom sentinel. -/
abbrev Port (n : ℕ) := Option (Fin n × ZMod 2)
abbrev Bond (n : ℕ) := Finset (Port n)

/-- Left and right ends of a label are swapped when its color is toggled. -/
def leftPort (g : Deck 2 n) (x : Fin n) : Port n := some (x,g.color x)

def rightPort (g : Deck 2 n) (x : Fin n) : Port n := some (x,g.color x+1)

def labelAt (g : Deck m n) (p : Fin n) : Fin n := g.pos.symm p

@[simp] theorem pos_labelAt (g : Deck m n) (p : Fin n) :
    g.pos (labelAt g p) = p := by simp [labelAt]

@[simp] theorem labelAt_pos (g : Deck m n) (x : Fin n) :
    labelAt g (g.pos x) = x := by simp [labelAt]

theorem labelAt_flip (g : Deck m n) (k p : Fin n) (e : ZMod m) :
    labelAt (g.flip k e) p = labelAt g (reverseAt k p) := by
  apply (g.flip k e).pos.injective
  rw [pos_labelAt, Deck.flip_pos, pos_labelAt]
  exact (reverseAt_involutive k p).symm

theorem leftPort_flip_touched (g : Deck 2 n) (k x : Fin n) (h : (g.pos x).val ≤ k.val) :
    leftPort (g.flip k 1) x = rightPort g x := by simp [leftPort,rightPort,h]

theorem rightPort_flip_touched (g : Deck 2 n) (k x : Fin n) (h : (g.pos x).val ≤ k.val) :
    rightPort (g.flip k 1) x = leftPort g x := by
  have h11 : (1:ZMod 2)+1=0 := by decide
  simp [leftPort,rightPort,h,add_assoc,h11]

theorem leftPort_flip_outside (g : Deck 2 n) (k x : Fin n) (h : k.val < (g.pos x).val) :
    leftPort (g.flip k 1) x = leftPort g x := by
  simp [leftPort,Nat.not_le.mpr h]

theorem rightPort_flip_outside (g : Deck 2 n) (k x : Fin n) (h : k.val < (g.pos x).val) :
    rightPort (g.flip k 1) x = rightPort g x := by
  simp [rightPort,Nat.not_le.mpr h]

/-- Bond at cut immediately after position p. At the last position it is the
bond with the bottom sentinel. Otherwise it is the unordered neighboring ports. -/
def bondAt (g : Deck 2 n) (p : Fin n) : Bond n :=
  if h : p.val+1 < n then
    {rightPort g (labelAt g p), leftPort g (labelAt g ⟨p.val+1,h⟩)}
  else {rightPort g (labelAt g p), none}

/-- Reflection of an uncut internal boundary under prefix reversal. -/
def cutReflect (k p : Fin n) : Fin n :=
  ⟨if p.val < k.val then k.val-1-p.val else p.val, by
    split
    · have := k.isLt
      omega
    · exact p.isLt⟩

theorem cutReflect_involutive (k : Fin n) : Function.Involutive (cutReflect k) := by
  intro p
  apply Fin.ext
  by_cases h : p.val < k.val
  · have hq : k.val-1-p.val < k.val := by omega
    simp only [cutReflect,h,ite_eq_left]
    rw [ite_eq_left hq]
    omega
  · simp [cutReflect,h]

theorem bondAt_flip_not_cut (g : Deck 2 n) (k p : Fin n) (hne : p≠k) :
    bondAt (g.flip k 1) p = bondAt g (cutReflect k p) := by
  by_cases h : p.val < k.val
  · have hp : p.val+1 < n := by have := k.isLt; omega
    let q := cutReflect k p
    have hq : q.val=k.val-1-p.val := by simp [q,cutReflect,h]
    have hqn : q.val+1<n := by have := k.isLt; omega
    have hrp : reverseAt k p = ⟨q.val+1,hqn⟩ := by
      apply Fin.ext
      rw [reverseAt_val_le _ _ (Nat.le_of_lt h)]
      change k.val-p.val=q.val+1
      omega
    have hrs : reverseAt k ⟨p.val+1,hp⟩=q := by
      apply Fin.ext
      rw [reverseAt_val_le _ _ (by change p.val+1 ≤ k.val; omega)]
      change k.val-(p.val+1)=q.val
      omega
    rw [bondAt, dite_eq_left hp]
    change {rightPort (g.flip k 1) (labelAt (g.flip k 1) p),
      leftPort (g.flip k 1) (labelAt (g.flip k 1) ⟨p.val+1,hp⟩)} = bondAt g q
    simp only [labelAt_flip,hrp,hrs]
    rw [bondAt,dite_eq_left hqn]
    have ht1 : (g.pos (labelAt g ⟨q.val+1,hqn⟩)).val ≤ k.val := by
      rw [pos_labelAt]
      change q.val+1 ≤ k.val
      omega
    have ht2 : (g.pos (labelAt g q)).val ≤ k.val := by rw [pos_labelAt]; omega
    rw [rightPort_flip_touched g k _ ht1,leftPort_flip_touched g k _ ht2]
    exact Finset.pair_comm _ _
  · have hgt : k.val < p.val := by
      have hpne : p.val ≠ k.val := fun he => hne (Fin.ext he)
      omega
    have hq : cutReflect k p=p := by apply Fin.ext; simp [cutReflect,h]
    rw [hq]
    have hrp : reverseAt k p=p := Fin.ext (reverseAt_val_gt k p hgt)
    by_cases hp : p.val+1<n
    · have hrs : reverseAt k ⟨p.val+1,hp⟩=⟨p.val+1,hp⟩ :=
        Fin.ext (reverseAt_val_gt k _ (by change k.val < p.val+1; omega))
      rw [bondAt,dite_eq_left hp,bondAt,dite_eq_left hp]
      simp only [labelAt_flip,hrp,hrs]
      have ht1 : k.val < (g.pos (labelAt g p)).val := by rw [pos_labelAt]; exact hgt
      have ht2 : k.val < (g.pos (labelAt g ⟨p.val+1,hp⟩)).val := by
        rw [pos_labelAt]
        change k.val < p.val+1
        omega
      rw [rightPort_flip_outside g k _ ht1,leftPort_flip_outside g k _ ht2]
    · rw [bondAt,dite_eq_right hp,bondAt,dite_eq_right hp,labelAt_flip,hrp,rightPort_flip_outside]
      rw [pos_labelAt]
      exact hgt


theorem rightPort_injective (g : Deck 2 n) : Function.Injective (rightPort g) := by
  intro x y h
  unfold rightPort at h
  exact congrArg Prod.fst (Option.some.inj h)

theorem rightPort_ne_leftPort (g : Deck 2 n) (x y : Fin n) :
    rightPort g x ≠ leftPort g y := by
  intro h
  unfold rightPort leftPort at h
  have hp := Option.some.inj h
  have he : x=y := congrArg Prod.fst hp
  subst y
  have hcolor : g.color x+1=g.color x := congrArg Prod.snd hp
  have hone : (1:ZMod 2)=0 := by simpa using add_left_cancel (show g.color x+1=g.color x+0 by simpa using hcolor)
  exact (by decide : (1:ZMod 2)≠0) hone

theorem rightPort_mem_bondAt (g : Deck 2 n) (p q : Fin n) :
    rightPort g (labelAt g p) ∈ bondAt g q ↔ p=q := by
  unfold bondAt
  split_ifs with h
  · simp only [mem_insert, mem_singleton, rightPort_ne_leftPort, or_false]
    rw [(rightPort_injective g).eq_iff]
    exact g.pos.symm.injective.eq_iff
  · simp only [mem_insert, mem_singleton, rightPort, Option.some_ne_none, or_false]
    constructor
    · intro he
      exact g.pos.symm.injective (congrArg Prod.fst (Option.some.inj he))
    · intro he
      subst q
      rfl

theorem bondAt_injective (g : Deck 2 n) : Function.Injective (bondAt g) := by
  intro p q h
  have hp : rightPort g (labelAt g p) ∈ bondAt g p := (rightPort_mem_bondAt g p p).mpr rfl
  rw [h] at hp
  exact (rightPort_mem_bondAt g p q).mp hp

def bondSet (g : Deck 2 n) : Finset (Bond n) := Finset.univ.image (bondAt g)

def allowedSet (g : Deck 2 n) (k : Fin n) : Finset (Bond n) :=
  (Finset.univ.erase k).image (bondAt g)

theorem card_bondSet (g : Deck 2 n) : (bondSet g).card=n := by
  rw [bondSet, card_image_of_injective _ (bondAt_injective g), card_univ, Fintype.card_fin]

theorem card_allowedSet (g : Deck 2 n) (k : Fin n) : (allowedSet g k).card=n-1 := by
  rw [allowedSet, card_image_of_injective _ (bondAt_injective g), card_erase_of_mem (mem_univ k),
      card_univ, Fintype.card_fin]

@[simp] theorem cutReflect_fixed (k : Fin n) : cutReflect k k=k := by
  apply Fin.ext
  simp [cutReflect]

theorem cutReflect_ne (k p : Fin n) (h : p≠k) : cutReflect k p≠k := by
  intro he
  apply h
  apply (cutReflect_involutive k).injective
  simpa using he

theorem allowedSet_flip (g : Deck 2 n) (k : Fin n) :
    allowedSet (g.flip k 1) k = allowedSet g k := by
  ext B
  simp only [allowedSet,mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨p,hp,hB⟩
    refine ⟨cutReflect k p, cutReflect_ne k p hp, ?_⟩
    rw [← bondAt_flip_not_cut g k p hp]
    exact hB
  · rintro ⟨p,hp,hB⟩
    refine ⟨cutReflect k p, cutReflect_ne k p hp, ?_⟩
    rw [bondAt_flip_not_cut g k _ (cutReflect_ne k p hp),cutReflect_involutive k]
    exact hB

end
end Pancake
