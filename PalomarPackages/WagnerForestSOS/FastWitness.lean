module
public import MaskBridge
public import WagnerPoly

@[expose] public section
namespace Wagner
open Finset
open scoped BigOperators

def witnessCycle (C : Finset (Fin 12)) : Prop := C ∈ witnessCycles
instance : DecidablePred witnessCycle := fun _ => inferInstanceAs (Decidable (_ ∈ witnessCycles))

def we : Fin 12 := 10
def wf : Fin 12 := 11

def cyclesIn (m:ℕ) : List ℕ := witnessCycleMasks.filter (fun c=>c&&&m==c)

def forestFast (m:ℕ) : ℤ := if (cyclesIn m).isEmpty then 1 else 0

def cycleFast (a s:ℕ) : Option ℕ :=
  match cyclesIn (a|||3072) with
  | [c] => if (s|||3072)&&&c=(s|||3072) then some c else none
  | _ => none

theorem witnessCycleMasks_nodup : witnessCycleMasks.Nodup := by decide
theorem witnessCycleMasks_bound (c:ℕ)(hc:c∈witnessCycleMasks) : c<4096 := by
  have h : ∀ c ∈ witnessCycleMasks, c<4096 := by
    decide
  exact h c hc

theorem cyclesIn_mem (m c:ℕ) :
    c∈cyclesIn m ↔ c∈witnessCycleMasks ∧ maskSet c⊆maskSet m := by
  simp only [cyclesIn,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨hc,h⟩
    exact ⟨hc,(mask_subset_bits (witnessCycleMasks_bound c hc)).mpr h⟩
  · rintro ⟨hc,h⟩
    exact ⟨hc,(mask_subset_bits (witnessCycleMasks_bound c hc)).mp h⟩

theorem cycle_member_iff (C:Finset (Fin 12)) :
    witnessCycle C ↔ ∃ c∈witnessCycleMasks,maskSet c=C := by
  simp [witnessCycle,witnessCycles]

theorem inCycles_iff (m:ℕ)(C:Finset (Fin 12)) :
    (witnessCycle C ∧ C⊆maskSet m) ↔ ∃ c∈cyclesIn m,maskSet c=C := by
  rw [cycle_member_iff]
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,hsub⟩
    exact ⟨c,(cyclesIn_mem _ _).mpr ⟨hc,hsub⟩,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    have hh := (cyclesIn_mem _ _).mp hc
    exact ⟨⟨c,hh.1,rfl⟩,hh.2⟩

theorem forest_fast_eq (a:ℕ) :
    fval witnessCycle (maskSet a)=forestFast a := by
  have h : forest witnessCycle (maskSet a) ↔ (cyclesIn a).isEmpty=true := by
    rw [List.isEmpty_iff]
    constructor
    · intro hf
      by_contra hn
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ hn
      have hh := (inCycles_iff a (maskSet c)).mpr ⟨c,hc,rfl⟩
      exact hf _ hh.1 hh.2
    · intro he C hC hsub
      obtain ⟨c,hc,_⟩ := (inCycles_iff a C).mp ⟨hC,hsub⟩
      rw [he] at hc
      exact List.not_mem_nil hc
  simp [fval,forestFast,h]

theorem cyclesIn_nodup (a:ℕ) : (cyclesIn a).Nodup :=
  witnessCycleMasks_nodup.filter _

theorem maskSet_ef : maskSet 3072=({we,wf}:Finset (Fin 12)) := by decide

theorem maskSet_we : maskSet 1024=({we}:Finset (Fin 12)) := by decide
theorem maskSet_wf : maskSet 2048=({wf}:Finset (Fin 12)) := by decide

theorem maskSet_avoid : maskSet 1023=efAvoid we wf := by decide

theorem mask_avoid (a:ℕ)(ha:a<1024) : maskSet a⊆efAvoid we wf := by
  rw [←maskSet_avoid]
  apply (subset_mask_iff _ _).mpr
  intro i hi hbit
  have hi' : i<10 := by
    by_contra hn
    have hh := Nat.testBit_lt_two_pow (i:=i)
      (lt_of_lt_of_le (show a<2^10 from ha) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hh] at hbit
    contradiction
  change (2^10-1).testBit i = true
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi']

theorem mask_or_ef (a:ℕ) : maskSet (a|||3072)=insert we (insert wf (maskSet a)) := by
  rw [maskSet_or,maskSet_ef]
  ext i; simp

theorem cycle_fast_iff (a s:ℕ)(ha:a<1024)(hs:s<1024) (C:Finset (Fin 12)) :
    aCycle witnessCycle we wf (maskSet s) (maskSet a) C ↔
      ∃ c,cycleFast a s=some c ∧ maskSet c=C := by
  have havoid := mask_avoid a ha
  have hmask : ∀ c∈cyclesIn (a|||3072),c<4096 := fun c hc =>
    witnessCycleMasks_bound c ((cyclesIn_mem _ _).mp hc).1
  constructor
  · intro h
    obtain ⟨c,hc,hce⟩ := (inCycles_iff (a|||3072) C).mp ⟨h.2.2.1,by
      rw [mask_or_ef]; exact h.2.2.2.2.1⟩
    have hall : ∀ z ∈ cyclesIn (a|||3072), z=c := by
      intro z hz
      apply maskSet_inj (hmask z hz) (hmask c hc)
      have hh := (inCycles_iff (a|||3072) (maskSet z)).mpr ⟨z,hz,rfl⟩
      rw [mask_or_ef] at hh
      exact (h.2.2.2.2.2 _ hh.1 hh.2).trans hce.symm
    have hsingle : cyclesIn (a|||3072)=[c] := by
      have hl := cyclesIn_nodup (a|||3072)
      generalize hL : cyclesIn (a|||3072)=L at hl hc hall ⊢
      cases L with
      | nil => simp at hc
      | cons z zs =>
        have hz : z=c := hall z (by simp)
        subst z
        have hTail : zs=[] := by
          cases zs with
          | nil => rfl
          | cons x xs =>
            have hx : x=c := hall x (by simp)
            subst x
            simp at hl
        simp [hTail]
    have hs' : (s|||3072)&&&c=(s|||3072) := by
      apply (mask_subset_bits (Nat.or_lt_two_pow (show s<2^12 by omega) (by decide))).mp
      rw [mask_or_ef,hce]
      exact h.2.2.2.1
    exact ⟨c,by simp [cycleFast,hsingle,hs'],hce⟩
  · rintro ⟨c,hc,rfl⟩
    unfold cycleFast at hc
    split at hc
    next z he =>
      split at hc
      next hn =>
        simp only [Option.some.injEq] at hc
        subst z
        have hcmem : c∈cyclesIn (a|||3072) := by rw [he]; simp
        have hh := (inCycles_iff (a|||3072) (maskSet c)).mpr ⟨c,hcmem,rfl⟩
        rw [mask_or_ef] at hh
        have hsub : insert we (insert wf (maskSet s))⊆maskSet c := by
          rw [←mask_or_ef]
          exact (mask_subset_bits (Nat.or_lt_two_pow (show s<2^12 by omega) (by decide))).mpr hn
        refine ⟨havoid,?_,hh.1,hsub,hh.2,?_⟩
        · intro D hD hDa
          obtain ⟨z,hz,hze⟩:= (inCycles_iff (a|||3072) D).mp
            ⟨hD,by rw [mask_or_ef]; exact hDa.trans (fun _ hi=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))⟩
          rw [he] at hz
          simp only [List.mem_singleton] at hz
          subst z
          have hem : we∈maskSet c := hsub (by simp)
          rw [hze] at hem
          have : we∉maskSet a := fun hw => by
            have := havoid hw
            simp [efAvoid,we,wf] at this
          exact this (hDa hem)
        · intro D hD hDa
          obtain ⟨z,hz,hze⟩ := (inCycles_iff (a|||3072) D).mp
            ⟨hD,by rw [mask_or_ef]; exact hDa⟩
          rw [he] at hz
          simp only [List.mem_singleton] at hz
          subst z
          exact hze.symm
      next => simp at hc
    next => simp at hc

end Wagner
