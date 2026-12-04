module
public import CycleBlocks
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace FixedPermutation
open OptimalModPR
open scoped BigOperators
open Equiv
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

variable {C:Type*} [Fintype C] [Nonempty C] [DecidableEq C]
abbrev Orbit (π:Perm C)  :=  Quotient (Perm.SameCycle.setoid π)
noncomputable instance (π:Perm C) : Fintype (Orbit π)  :=  Fintype.ofFinite _
instance (π:Perm C) : Nonempty (Orbit π) := ⟨Quotient.mk _ (Classical.choice inferInstance)⟩
noncomputable instance (π:Perm C):DecidableEq (Orbit π):=Classical.decEq _

def orbitOf (π:Perm C)(a:C):Orbit π  :=  Quotient.mk _ a

def orbSet (π:Perm C)(o:Orbit π):Finset C  := 
  Finset.univ.filter (fun a  =>  orbitOf π a=o)

def orbLen (π:Perm C)(o:Orbit π):ℕ  :=  (orbSet π o).card

lemma rep_mem (π:Perm C)(o:Orbit π):o.out∈orbSet π o  :=  by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.out_eq o⟩

lemma orbLen_pos (π:Perm C)(o:Orbit π):0 < orbLen π o  := 
  Finset.card_pos.mpr ⟨o.out,rep_mem π o⟩

lemma mem_orbit_iff (π:Perm C)(o:Orbit π)(a:C):
    a∈orbSet π o ↔ orbitOf π a=o  :=  by classical simp [orbSet]

lemma orbitOf_apply (π:Perm C)(a:C):orbitOf π (π a)=orbitOf π a  :=  by
  apply Quotient.sound
  change π.SameCycle (π a) a
  exact (π.sameCycle_apply_left).mpr (Perm.SameCycle.refl π a)

lemma orbitOf_pow (π:Perm C)(a:C)(j:ℕ):orbitOf π ((π^j) a)=orbitOf π a  :=  by
  induction j with
  | zero  =>  simp
  | succ j ih  =>  rw [pow_succ',Perm.mul_apply,orbitOf_apply,ih]

lemma orbit_cycle (π:Perm C)(o:Orbit π):π.IsCycleOn (orbSet π o : Set C)  :=  by
  refine ⟨?_,?_⟩
  · apply π.bijOn
    intro a
    change π a∈orbSet π o ↔ a∈orbSet π o
    simp only [mem_orbit_iff,orbitOf_apply]
  · intro a ha b hb
    change a∈orbSet π o at ha
    change b∈orbSet π o at hb
    rw [mem_orbit_iff] at ha hb
    exact Quotient.exact (ha.trans hb.symm)

lemma orbLen_sum (π:Perm C):∑ o:Orbit π,orbLen π o=Fintype.card C  :=  by
  classical
  symm
  simpa only [Fintype.card,orbLen,orbSet] using
    (Finset.card_eq_sum_card_fiberwise (f := orbitOf π)
      (s := Finset.univ) (t := Finset.univ) (by intro a ha;simp))

/-- Read an actual original label, by its displacement around the
actual cycle of the target permutation. Singleton cycles are included. -/
def powerRead (π:Perm C)(o:Orbit π)(k:ZMod (orbLen π o)):C  := 
  (π ^ k.val) o.out

lemma powerRead_orbit (π:Perm C)(o:Orbit π)(k:ZMod (orbLen π o)):
    orbitOf π (powerRead π o k)=o  :=  by
  simp only [powerRead,orbitOf_pow]
  exact Quotient.out_eq o

lemma powerRead_inc (π:Perm C)(o:Orbit π)(k:ZMod (orbLen π o)):
    powerRead π o (k+1)=π (powerRead π o k)  :=  by
  let d := orbLen π o
  have hd:0 < d := orbLen_pos π o
  letI : NeZero d := ⟨by omega⟩
  change (π ^ (k+1).val) o.out=π ((π^k.val) o.out)
  have hk:k.val < d := ZMod.val_lt k
  have he:(k+1).val=(k.val+1)%d := by
    have h:(k+1:ZMod d)=((k.val+1:ℕ):ZMod d) := by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    rw [h,ZMod.val_natCast]
  rw [he,←Perm.mul_apply,←pow_succ']
  by_cases hlt:k.val+1 < d
  · rw [Nat.mod_eq_of_lt hlt]
  · have h:k.val+1=d := by omega
    rw [h,Nat.mod_self,pow_zero,Perm.one_apply]
    exact ((orbit_cycle π o).pow_card_apply (rep_mem π o)).symm

lemma powerRead_inj (π:Perm C)(o:Orbit π):
    Function.Injective (powerRead π o)  :=  by
  letI : NeZero (orbLen π o) := ⟨(orbLen_pos π o).ne'⟩
  intro a b hab
  have h :=  (orbit_cycle π o).injOn_pow_apply (rep_mem π o)
      (show a.val∈Set.Iio (orbLen π o) from ZMod.val_lt a)
      (show b.val∈Set.Iio (orbLen π o) from ZMod.val_lt b) hab
  exact ZMod.val_injective _ h

lemma powerRead_surj_orbit (π:Perm C)(o:Orbit π)(b:C)(hb:orbitOf π b=o):
    ∃ k:ZMod (orbLen π o),powerRead π o k=b  :=  by
  have hm: b∈orbSet π o := (mem_orbit_iff π o b).mpr hb
  rcases (orbit_cycle π o).exists_pow_eq (rep_mem π o) hm with ⟨j,hj,he⟩
  have hj' : j < orbLen π o := hj
  exact ⟨(j:ZMod (orbLen π o)),by rw [powerRead,ZMod.val_natCast_of_lt hj'];exact he⟩

def orbRead (π:Perm C)(o:Orbit π)(s i:ℕ):C  := 
  powerRead π o (cycleLabel (orbLen π o) s i)

lemma orbRead_cycle (π:Perm C)(o:Orbit π)(s i:ℕ)(hi:i < orbLen π o):
    orbRead π o s (mate (orbLen π o) s false (mate (orbLen π o) s true i))=
      π (orbRead π o s i)  :=  by
  let d := orbLen π o
  have hd:0 < d := orbLen_pos π o
  letI : NeZero d := ⟨hd.ne'⟩
  unfold orbRead
  by_cases h:2 ≤ d
  · rw [cycleLabel_increment (d := d) h hi,powerRead_inc]
  · have he:d=1 := by omega
    have hsub:Subsingleton (ZMod d) := by rw [he];infer_instance
    have heq:cycleLabel d s (mate d s false (mate d s true i))=
       cycleLabel d s i+1 := hsub.elim _ _
    rw [heq,powerRead_inc]

lemma readLabel_bijective (d s:ℕ)(hd:0 < d):
    Function.Bijective (fun i:Fin d => cycleLabel d s i.val)  :=  by
  letI : NeZero d := ⟨hd.ne'⟩
  by_cases h:2 ≤ d
  · exact cycleLabel_bijective h
  · have he:d=1 := by omega
    subst d
    exact ⟨fun a b _ => Subsingleton.elim a b,fun b => ⟨0,Subsingleton.elim _ _⟩⟩

lemma orbRead_count (π:Perm C)(o:Orbit π)(s:ℕ)(b:C):
    (∑ i:Fin (orbLen π o),if orbRead π o s i.val=b then (1:ℕ) else 0)=
      if orbitOf π b=o then 1 else 0  :=  by
  classical
  by_cases hb:orbitOf π b=o
  · rcases powerRead_surj_orbit π o b hb with ⟨k,hk⟩
    have hbij := readLabel_bijective (orbLen π o) s (orbLen_pos π o)
    rcases hbij.2 k with ⟨i,hi⟩
    have he:orbRead π o s i.val=b := by simp [orbRead,hi,hk]
    rw [ite_eq_left hb,Finset.sum_eq_single i]
    · simp [he]
    · intro j hj hji
      have hne:orbRead π o s j.val≠b := by
        intro hh
        apply hji
        exact hbij.1 (powerRead_inj π o (hh.trans he.symm))
      simp [hne]
    · simp
  · rw [ite_eq_right hb]
    apply Finset.sum_eq_zero
    intro i hi
    have hh:orbRead π o s i.val≠b := by
      intro h
      exact hb (h ▸ powerRead_orbit π o (cycleLabel (orbLen π o) s i.val))
    simp [hh]

#print axioms orbRead_cycle
#print axioms orbRead_count
end FixedPermutation
