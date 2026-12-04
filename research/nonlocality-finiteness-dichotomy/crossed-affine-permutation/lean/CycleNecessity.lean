module
public import BinaryRaw
public import CycleOrbits

@[expose] public section
noncomputable section
namespace FixedPermutation
open scoped BigOperators
open Equiv
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {C:Type}[Fintype C][Nonempty C][DecidableEq C]{n:ℕ}

def normalized (π:Perm C)(x y:Bool):Perm C := if x&&y then π else 1

def targetCell (π:Perm C)(x y:Bool)(a b:C):ℝ := 
  if b=normalized π x y a then 1/(Fintype.card C:ℝ) else 0

def supportPerfect (π:Perm C)(P:RawProtocol n C):Prop := 
  ∀ x y t,rawB P y (rawPair P x y t)=normalized π x y (rawA P x t)

def countA (P:RawProtocol n C)(x:Bool)(a:C):ℕ := 
  ∑ t:Fin n → Bool,if rawA P x t=a then 1 else 0

def countB (P:RawProtocol n C)(y:Bool)(b:C):ℕ := 
  ∑ t:Fin n → Bool,if rawB P y t=b then 1 else 0

lemma support_count_link (π:Perm C)(P:RawProtocol n C)(h:supportPerfect π P)
    (x y:Bool)(a:C):countA P x a=countB P y (normalized π x y a)  :=  by
  unfold countA countB
  apply Fintype.sum_equiv (rawPair P x y) _ _
  intro t
  rw [h x y t]
  simp [Equiv.apply_eq_iff_eq]

lemma countA_invariant (π:Perm C)(P:RawProtocol n C)(h:supportPerfect π P)
    (a:C):countA P false (π a)=countA P false a  :=  by
  have h00 := support_count_link π P h false false a
  have h10 := support_count_link π P h true false a
  have h01 := support_count_link π P h false true (π a)
  have h11 := support_count_link π P h true true a
  simp only [normalized,Bool.false_and,Bool.and_false,Bool.and_true,
    ite_true,ite_false,Bool.false_eq_true,Perm.one_apply] at h00 h10 h01 h11
  exact h01.trans (h11.symm.trans (h10.trans h00.symm))

lemma countA_total (P:RawProtocol n C):
    ∑ a:C,countA P false a=2^n  :=  by
  unfold countA
  rw [Finset.sum_comm]
  have he:∀ t:Fin n → Bool,(∑ a:C,if rawA P false t=a then (1:ℕ) else 0)=1 := by
    intro t
    rw [Finset.sum_eq_single (rawA P false t)]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  simp_rw [he]
  simp [Fintype.card_fun]

lemma countA_constant_orbit (π:Perm C)(P:RawProtocol n C)
    (h:supportPerfect π P)(a:C)(o:Orbit π)(ha:orbitOf π a=o):
    countA P false a=countA P false o.out  :=  by
  have he:orbitOf π o.out=orbitOf π a := (Quotient.out_eq o).trans ha.symm
  have hz:π.SameCycle o.out a := Quotient.exact he
  rcases hz.exists_nat_pow_eq with ⟨i,hi⟩
  rw [←hi]
  clear hi hz he ha a
  induction i with
  | zero  =>  simp
  | succ i ih  =>  rw [pow_succ',Perm.mul_apply,countA_invariant π P h,ih]

lemma support_integer_counts (π:Perm C)(P:RawProtocol n C)(h:supportPerfect π P):
    ∃ c:Orbit π → ℕ,∑ o,orbLen π o*c o=2^n  :=  by
  refine ⟨fun o => countA P false o.out,?_⟩
  rw [←countA_total P]
  symm
  have hf:∀ a∈(Finset.univ:Finset C),orbitOf π a∈(Finset.univ:Finset (Orbit π)) := by simp
  rw [←Finset.sum_fiberwise_of_maps_to hf (fun a => countA P false a)]
  apply Finset.sum_congr rfl
  intro o ho
  change (∑ a∈(orbSet π o),countA P false a)=_
  have he:(∑ a∈orbSet π o,countA P false a)=∑ a∈orbSet π o,countA P false o.out := by
    apply Finset.sum_congr rfl
    intro a ha
    exact countA_constant_orbit π P h a o ((mem_orbit_iff π o a).mp ha)
  rw [he]
  simp [orbLen,Nat.mul_comm]

lemma rawCell_nonneg (P:RawProtocol n C)(x y:Bool)(a b:C):
    0 ≤ rawCell P x y a b  :=  by
  unfold rawCell
  positivity

/-- A forbidden cell occupied by an actual deterministic labelled
transcript has strictly positive probability. -/
lemma rawCell_pos_of_tape (P:RawProtocol n C)(x y:Bool)(t:Fin n → Bool):
    0 < rawCell P x y (rawA P x t) (rawB P y (rawPair P x y t))  :=  by
  unfold rawCell
  apply div_pos _ (by positivity)
  let f := fun u:Fin n→Bool => if rawA P x u=rawA P x t ∧
    rawB P y (rawPair P x y u)=rawB P y (rawPair P x y t) then (1:ℝ) else 0
  have hle:f t ≤ ∑ u,f u := Finset.single_le_sum (fun u hu=>by dsimp [f];positivity) (Finset.mem_univ t)
  have he:f t=1 := by simp [f]
  rw [he] at hle
  change 0 < ∑ u,f u
  linarith

/-- Ordinary finite seed mixtures with fixed budget. Zero support
cells force each positively weighted seed to obey the deterministic
permutation relation. -/
structure FiniteRealization (π:Perm C)(n:ℕ) where
  K:ℕ
  P:Fin K → RawProtocol n C
  w:Fin K → ℝ
  w_nonneg:∀ k,0 ≤ w k
  w_sum:∑ k,w k=1
  law:∀ x y a b,(∑ k,w k*rawCell (P k) x y a b)=targetCell π x y a b

lemma some_seed_perfect (π:Perm C)(h:FiniteRealization π n):
    ∃ k,supportPerfect π (h.P k)  :=  by
  have hex:∃ k,0 < h.w k := by
    by_contra hno
    push Not at hno
    have : (∑ k,h.w k) ≤ 0 := Finset.sum_nonpos (fun k hk => hno k)
    linarith [h.w_sum]
  obtain ⟨k,hk⟩ := hex
  refine ⟨k,?_⟩
  intro x y t
  by_contra hbad
  let a := rawA (h.P k) x t
  let b := rawB (h.P k) y (rawPair (h.P k) x y t)
  have hl := h.law x y a b
  simp [targetCell,show b≠normalized π x y a from hbad] at hl
  have hp:0 < h.w k*rawCell (h.P k) x y a b := 
    mul_pos hk (rawCell_pos_of_tape _ _ _ _)
  have hle:h.w k*rawCell (h.P k) x y a b ≤ ∑ j,h.w j*rawCell (h.P j) x y a b := 
    Finset.single_le_sum (fun j hj => mul_nonneg (h.w_nonneg j) (rawCell_nonneg _ _ _ _ _))
      (Finset.mem_univ k)
  linarith

/-- Necessary arithmetic criterion, for any finite actual local order
and any finite ordinary shared-randomness mixture. -/
theorem finite_realization_integer (π:Perm C)(h:FiniteRealization π n):
    ∃ c:Orbit π → ℕ,∑ o,orbLen π o*c o=2^n  :=  by
  obtain ⟨k,hk⟩ := some_seed_perfect π h
  exact support_integer_counts π (h.P k) hk

#print axioms finite_realization_integer
end FixedPermutation
