module
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Fin
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Nodup

@[expose] public section
namespace Wagner
open Finset

def maskSetN (n m : Nat) : Finset (Fin n) := univ.filter (fun i => m.testBit i.val)

@[simp] theorem mem_maskSetN (n m : Nat) (i : Fin n) :
    i ∈ maskSetN n m ↔ m.testBit i.val = true := by simp [maskSetN]

-- Enumerate submasks by adding one selected bit at a time.
def submasks : Nat → Nat → List Nat
  | 0, _ => [0]
  | n+1,m =>
    let l := submasks n m
    if m.testBit n then l ++ l.map (fun a => a ||| 2^n) else l

theorem submask_bound (n m a : Nat) (ha : a ∈ submasks n m) : a < 2^n := by
  induction n generalizing a with
  | zero => simpa [submasks] using ha
  | succ n ih =>
    simp only [submasks] at ha
    split at ha
    · simp only [List.mem_append, List.mem_map] at ha
      rcases ha with h | ⟨x,h,rfl⟩
      · have := ih _ h
        rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega
      · have hx := ih _ h
        apply Nat.or_lt_two_pow (lt_trans hx (by rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega))
        rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega
    · have := ih _ ha
      rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega

theorem submask_bits (n m a : Nat) :
    a ∈ submasks n m ↔ a < 2^n ∧ ∀ i < n, a.testBit i = true → m.testBit i = true := by
  induction n generalizing a with
  | zero => simp [submasks, Nat.lt_one_iff]
  | succ n ih =>
    simp only [submasks]
    by_cases h : m.testBit n = true
    · rw [ite_eq_left h, List.mem_append, List.mem_map]
      constructor
      · rintro (ha | ⟨x,hx,rfl⟩)
        · obtain ⟨ha,hb⟩ := (ih _).mp ha
          refine ⟨lt_trans ha (by rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega), ?_⟩
          intro i hi hai
          by_cases h' : i<n
          · exact hb i h' hai
          · have : i=n := by omega
            simpa [this] using h
        · obtain ⟨hx,hb⟩ := (ih _).mp hx
          refine ⟨Nat.or_lt_two_pow (lt_trans hx (by rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega)) (by rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega), ?_⟩
          intro i hi hai
          by_cases h' : i<n
          · rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (show n ≠ i by omega), Bool.or_false] at hai
            exact hb i h' hai
          · have : i=n := by omega
            simpa [this] using h
      · rintro ⟨ha,hb⟩
        by_cases ha' : a < 2^n
        · exact Or.inl ((ih _).mpr ⟨ha',fun i hi => hb i (by omega)⟩)
        · right
          let x := a ^^^ 2^n
          have hx' : a.testBit n = true :=
            Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) ha
          have hx : x < 2^n := by
            apply Nat.lt_pow_two_of_testBit
            intro i hi
            rw [show x = a ^^^ 2^n by rfl,Nat.testBit_xor,Nat.testBit_two_pow]
            by_cases heq : i=n
            · simp [heq,hx']
            · have hia : a.testBit i = false := Nat.testBit_lt_two_pow
                (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hia,show n≠i by omega]
          refine ⟨x,(ih _).mpr ⟨hx,?_⟩,?_⟩
          · intro i hi hxi
            rw [show x=a^^^2^n by rfl,Nat.testBit_xor,Nat.testBit_two_pow,
              decide_eq_false (show n ≠ i by omega), Bool.xor_false] at hxi
            exact hb i (by omega) hxi
          · apply Nat.eq_of_testBit_eq
            intro i
            rw [show x = a^^^2^n by rfl,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow]
            by_cases hi : i=n
            · simp [hi,hx']
            · simp [show n≠i by omega]
    · have h' : m.testBit n = false := Bool.eq_false_of_not_eq_true h
      rw [ite_eq_right h]
      constructor
      · intro ha
        obtain ⟨ha,hb⟩ := (ih _).mp ha
        refine ⟨lt_trans ha (by rw [pow_succ]; have hp : 0 < 2^n := Nat.pow_pos (by decide); omega),?_⟩
        intro i hi hai
        by_cases hi' : i<n
        · exact hb i hi' hai
        · have : i=n := by omega
          have hf := Nat.testBit_lt_two_pow (i:=n) ha
          simp [this,hf] at hai
      · rintro ⟨ha,hb⟩
        apply (ih _).mpr
        refine ⟨?_,fun i hi => hb i (by omega)⟩
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        by_cases he : i=n
        · cases hia : a.testBit i
          · rfl
          · have := hb i (by omega) hia
            simp [he,h'] at this
        · exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))

theorem submasks_nodup (n m : Nat) : (submasks n m).Nodup := by
  induction n with
  | zero => simp [submasks]
  | succ n ih =>
    simp only [submasks]
    split
    · rw [List.nodup_append]
      refine ⟨ih,?_ ,?_⟩
      · apply List.Nodup.map_on _ ih
        intro a ha b hb h
        have ta := submask_bound n m a ha
        have tb := submask_bound n m b hb
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i<n
        · have hh := congrArg (fun x:Nat => x.testBit i) h
          simpa only [Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false (show n ≠ i by omega),
            Bool.or_false] using hh
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ta (Nat.pow_le_pow_right (by decide) (by omega))),
             Nat.testBit_lt_two_pow (lt_of_lt_of_le tb (Nat.pow_le_pow_right (by decide) (by omega)))]
      · intro a ha b hb h
        rcases List.mem_map.mp hb with ⟨x,hx,rfl⟩
        have ta := submask_bound n m a ha
        have hh := congrArg (fun x:Nat=>x.testBit n) h
        simp [Nat.testBit_or,Nat.testBit_lt_two_pow ta] at hh
    · exact ih

end Wagner
