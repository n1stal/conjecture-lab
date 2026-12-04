module
public import CycleOrbits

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

lemma blocks_of_counts {I:Type*}[Fintype I][DecidableEq I](d c:I → ℕ):
    ∃ bs:List I,blockSize d bs=∑ a,d a*c a ∧ ∀ a,bs.count a=c a  :=  by
  have aux (S:Finset I):∃ bs:List I,blockSize d bs=∑ a∈S,d a*c a  ∧
      ∀ a,bs.count a=if a∈S then c a else 0  :=  by
    induction S using Finset.induction_on with
    | empty  =>  exact ⟨[],by simp [blockSize],by simp⟩
    | @insert a S ha ih  => 
      obtain ⟨bs,hsize,hcount⟩ := ih
      refine ⟨List.replicate (c a) a++bs,?_,?_⟩
      · rw [blockSize,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
          Finset.sum_insert ha,←hsize]
        simp [blockSize,Nat.mul_comm]
      · intro b
        rw [List.count_append,hcount,List.count_replicate]
        by_cases he:b=a
        · subst b
          simp [ha]
        · simp [he,Ne.symm he]
  obtain ⟨bs,hsize,hcount⟩ := aux Finset.univ
  exact ⟨bs,hsize,by simpa using hcount⟩

/-- One readout of a specified output label occurs in each complete
block of its own orbit, independently of that block's starting parity. -/
theorem count_block_read {C:Type*}[Fintype C][Nonempty C][DecidableEq C]
    (π:Perm C)(bs:List (Orbit π))(s:ℕ)(b:C):
    (∑ i:Fin (blockSize (orbLen π) bs),
      if readBlock (orbLen π) (orbRead π) bs s i.val=b then (1:ℕ) else 0)=
      bs.count (orbitOf π b)  :=  by
  induction bs generalizing s with
  | nil  =>  simp [blockSize]
  | cons a bs ih  => 
    change (∑ i:Fin (orbLen π a+blockSize (orbLen π) bs),
       if readBlock (orbLen π) (orbRead π) (a::bs) s i.val=b then (1:ℕ) else 0)=
       (a::bs).count (orbitOf π b)
    rw [Fin.sum_univ_add]
    have hleft:(∑ i:Fin (orbLen π a),if readBlock (orbLen π) (orbRead π) (a::bs) s
        (Fin.castAdd (blockSize (orbLen π) bs) i).val=b then (1:ℕ) else 0)=
        if orbitOf π b=a then 1 else 0 := by
      have he:(∑ i:Fin (orbLen π a),if readBlock (orbLen π) (orbRead π) (a::bs) s
          (Fin.castAdd (blockSize (orbLen π) bs) i).val=b then (1:ℕ) else 0)=
          ∑ i:Fin (orbLen π a),if orbRead π a s i.val=b then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Fin.val_castAdd,readBlock_left i.isLt]
      rw [he,orbRead_count]
    have hright:(∑ i:Fin (blockSize (orbLen π) bs),if readBlock (orbLen π) (orbRead π)
        (a::bs) s (Fin.natAdd (orbLen π a) i).val=b then (1:ℕ) else 0)=
        bs.count (orbitOf π b) := by
      have he:(∑ i:Fin (blockSize (orbLen π) bs),if readBlock (orbLen π) (orbRead π)
          (a::bs) s (Fin.natAdd (orbLen π a) i).val=b then (1:ℕ) else 0)=
          ∑ i:Fin (blockSize (orbLen π) bs),if readBlock (orbLen π) (orbRead π)
            bs (s+orbLen π a) i.val=b then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Fin.val_natAdd,readBlock_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rw [he,ih]
    rw [hleft,hright]
    by_cases he:orbitOf π b=a
    · simp [he,List.count_cons,Nat.add_comm]
    · simp [he,Ne.symm he,List.count_cons]

/-- Use the strict full Gray path to identify every labelled tape
with one rank. This also certifies uniform rank because this is a
bijection onto the entire 2^n-element tape space. -/
def tapeAt (n:ℕ)(i:Fin (2^n)):Fin n → Bool  := 
  fun j => bitAt (wordAt (fullPath n) i.val) j.val

lemma full_word_length {n i:ℕ}(hi:i < 2^n):(wordAt (fullPath n) i).length=n := 
  (fullPath_path n).1 _ (wordAt_mem (by rw [fullPath_length];exact hi))

lemma tapeAt_inj (n:ℕ):Function.Injective (tapeAt n)  :=  by
  intro i j h
  have he:wordAt (fullPath n) i.val=wordAt (fullPath n) j.val := by
    apply word_eq_of_bits (by rw [full_word_length i.isLt,full_word_length j.isLt])
    intro k hk
    rw [full_word_length i.isLt] at hk
    exact congrFun h ⟨k,hk⟩
  apply Fin.ext
  apply wordAt_injective (fullPath_path n).2.1
    (by rw [fullPath_length];exact i.isLt)
    (by rw [fullPath_length];exact j.isLt) he

def tapeEquiv (n:ℕ):Fin (2^n)≃(Fin n → Bool) := 
  Equiv.ofBijective (tapeAt n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨tapeAt_inj n,by simp [Fintype.card_fun]⟩)

lemma tapeAt_rank {n i:ℕ}{tape:ℕ → Bool}(hi:i < 2^n)
    (h:tapePrefix tape n=wordAt (fullPath n) i):
    tapeAt n ⟨i,hi⟩=(fun j:Fin n => tape j.val)  :=  by
  funext j
  simp only [tapeAt,←h,prefix_bit _ j.isLt]

#print axioms count_block_read
#print axioms tapeEquiv
end FixedPermutation
