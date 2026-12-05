module
public import SSCycleHost
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

private lemma slots_power (q : ℕ) : cycleSlots q = 2^(q+14) := by
  simp [cycleSlots,cycleL,pow_add]
  ring

private lemma cycleHost_pow_bound (q : ℕ) : cycleHost q+1 ≤ 2^(2*q+33) := by
  have hs : 0 < cycleSlots q := by unfold cycleSlots cycleL; positivity
  have hh := Nat.mul_le_mul_left (cycleSlots q) (show 1 ≤ cycleSlots q by omega)
  have he : 2^(2*q+33) = 32 * cycleSlots q * cycleSlots q := by
    rw [slots_power,show 2*q+33=5+(q+14)+(q+14) by omega,pow_add,pow_add]
    norm_num
  rw [he]
  unfold cycleHost
  nlinarith

private lemma sq_le_two_pow {q : ℕ} (h : 4≤q) : q*q ≤ 2^q := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    have hm:= Nat.mul_le_mul_left i hi
    nlinarith

/-- The two-colour union witnesses defeat every fixed polynomial. -/
theorem cycle_witness_grows (C k : ℕ) : ∃ q,C*(cycleHost q+1)^k < cycleN q := by
  let q := C+100*k+100
  refine ⟨q,?_⟩
  have hs := sq_le_two_pow (q:=q) (by dsimp [q];omega)
  have hC : C ≤ 2^C := (show C < 2^C from Nat.lt_two_pow_self).le
  have he : C + (2*q+33)*k < 2*cycleL q := by
    unfold cycleL
    dsimp [q] at hs ⊢
    nlinarith [Nat.zero_le (C*C),Nat.zero_le (k*k),Nat.zero_le (C*k)]
  calc
    _ ≤ 2^C * (2^(2*q+33))^k := Nat.mul_le_mul hC (Nat.pow_le_pow_left (cycleHost_pow_bound q) k)
    _ = 2^(C+(2*q+33)*k) := by rw [← pow_mul, ← pow_add]
    _ < cycleN q := Nat.pow_lt_pow_right (by decide) he

private lemma cycleHost_next (q : ℕ) :
    cycleHost (q+1) ≤ (16384*(2*cycleL q))^2 := by
  have hs : 0 < cycleL q := by unfold cycleL; positivity
  have he : cycleL (q+1) = 2*cycleL q := by unfold cycleL;rw [pow_succ];ring
  unfold cycleHost cycleSlots
  rw [he]
  have hh:=Nat.mul_le_mul_left (cycleL q) (show 1 ≤ cycleL q by omega)
  nlinarith

/-- Not just a subsequence: each sufficiently large host admits an embedded
witness of cardinality at least two to a constant times its square root. -/
theorem cycle_witness_forall_large (n : ℕ) (hn : cycleHost 0 ≤ n) :
    ∃ q, cycleHost q ≤ n ∧ 2^(n.sqrt / 16384) ≤ cycleN q := by
  have hex : ∃ q,n < cycleHost q := by
    refine ⟨n,?_⟩
    have ht : n < 2^n := Nat.lt_two_pow_self
    unfold cycleHost cycleSlots cycleL
    nlinarith
  have hfirst := Nat.find_spec hex
  obtain ⟨q,hq⟩ : ∃ q, Nat.find hex=q+1 := by
    have hh : Nat.find hex≠0 := by
      intro hz
      rw [hz] at hfirst
      omega
    exact ⟨Nat.find hex-1,by omega⟩
  have hprev := Nat.find_min hex (show q < Nat.find hex by omega)
  rw [hq] at hfirst
  have hb := cycleHost_next q
  have hs := Nat.sqrt_le' n
  have hsq : n.sqrt ≤ 16384*(2*cycleL q) := by nlinarith
  refine ⟨q,by omega,?_⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms cycle_witness_grows
#print axioms cycle_witness_forall_large
end SSGraphIntersections.UnionCounterexample
