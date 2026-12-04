module
public import FixedProtocol
public import CycleCounts
public import CycleGCD

@[expose] public section
noncomputable section
namespace FixedPermutation
open FiniteQuantumNoUnit OptimalModPR
open Equiv
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {C:Type}[Fintype C][Nonempty C][DecidableEq C]

/-- Complete fixed finite binary PR resource classification for a
normalized two-input uniform permutation table. The criterion is the
gcd of its actual cycle lengths, not that every cycle is dyadic.
Arbitrary distinct adaptive local query orders and ordinary mixtures
are allowed. The sufficient construction is a literal finite local
decision tree, with Bob's order already nonadaptive. -/
theorem finite_normalized_exact_iff (π:Perm C):
    (∃ n:ℕ,Nonempty (FiniteRealization π n)) ↔
      ∃ r:ℕ,Finset.univ.gcd (orbLen π)=2^r  :=  by
  constructor
  · rintro ⟨n,⟨h⟩⟩
    obtain ⟨c,hc⟩ := finite_realization_integer π h
    apply (orbit_integer_counts_iff π).mp
    refine ⟨n,fun o => (c o:ℤ),?_⟩
    have hh := congrArg (fun k:ℕ=>(k:ℤ)) hc
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh
  · intro hg
    have hz:∃ n:ℕ,∃ z:Orbit π → ℤ,∑ o,(orbLen π o:ℤ)*z o=(2:ℤ)^n := 
      (orbit_integer_counts_iff π).mpr hg
    obtain ⟨n,K,c,w,hw0,hw1,hc,hm⟩ := 
      exists_uniform_counts (orbLen π) (orbLen_pos π) hz
    have hex:∀ k:Fin K,∃ bs:List (Orbit π),
        blockSize (orbLen π) bs=2^n ∧ ∀ o,bs.count o=c k o := by
      intro k
      obtain ⟨bs,hs,hh⟩ := blocks_of_counts (orbLen π) (c k)
      exact ⟨bs,hs.trans (hc k),hh⟩
    choose bs hsize hcount using hex
    refine ⟨n,⟨⟨K,fun k => fixedProtocol π (bs k) n,w,hw0,hw1,?_⟩⟩⟩
    intro x y a b
    simp_rw [fixed_cell_count π _ _ (hsize _)]
    unfold targetCell
    by_cases h:b=normalized π x y a
    · simp only [hcount,ite_eq_left h,←mul_div_assoc]
      rw [←Finset.sum_div,hm,←Nat.cast_sum,orbLen_sum]
      have hn:(2:ℝ)^n≠0 := pow_ne_zero _ (by norm_num)
      have hC:(Fintype.card C:ℝ)≠0 := by
        exact_mod_cast Fintype.card_ne_zero
      field_simp
    · simp [h]

/-- Deterministic local relabeling changes only terminal outcomes, not
which physical box is queried, which input is used, or which outputs
are seen. -/
def mapTree {D E:Type}(f:D → E):BTree D → BTree E
  | .leaf a => .leaf (f a)
  | .query j x k => .query j x (fun b => mapTree f (k b))

lemma mapTree_wf {D E:Type}(f:D → E)(t:BTree D)(R:Finset ℕ)(h:WF R t):
    WF R (mapTree f t)  :=  by
  induction t generalizing R with
  | leaf a => trivial
  | query j x k ih => 
    exact ⟨h.1,fun b => ih b _ (h.2 b)⟩

lemma mapTree_input {D E:Type}(f:D → E)(t:BTree D)(a:Tape):
    inputs (mapTree f t) a=inputs t a := by
  induction t with
  | leaf x => rfl
  | query j x k ih => simp [mapTree,inputs,ih]

lemma mapTree_output {D E:Type}(f:D → E)(t:BTree D)(a:Tape):
    output (mapTree f t) a=f (output t a) := by
  induction t with
  | leaf x => rfl
  | query j x k ih => simp [mapTree,output,ih]

lemma mapTree_translate {D E:Type}(f:D → E)(t:BTree D)(a b:Tape):
    translate (mapTree f t) a b=translate t a b := by
  induction t with
  | leaf x => rfl
  | query j x k ih => simp [mapTree,translate,ih]

def relabel {D E:Type}{n:ℕ}(P:RawProtocol n D)(F G:Bool → D → E):RawProtocol n E where
  alice x := mapTree (F x) (P.alice x)
  bob y := mapTree (G y) (P.bob y)
  alice_wf x := mapTree_wf _ _ _ (P.alice_wf x)
  bob_wf y := mapTree_wf _ _ _ (P.bob_wf y)

lemma relabel_A {D E:Type}{n:ℕ}(P:RawProtocol n D)(F G:Bool → D → E)(x:Bool)(a:Fin n → Bool):
    rawA (relabel P F G) x a=F x (rawA P x a) := 
  mapTree_output _ _ _

lemma relabel_B {D E:Type}{n:ℕ}(P:RawProtocol n D)(F G:Bool → D → E)(y:Bool)(b:Fin n → Bool):
    rawB (relabel P F G) y b=G y (rawB P y b) := 
  mapTree_output _ _ _

lemma relabel_pair {D E:Type}{n:ℕ}(P:RawProtocol n D)(F G:Bool → D → E)(x y:Bool)(a:Fin n → Bool):
    rawPair (relabel P F G) x y a=rawPair P x y a := by
  change restrict (translate (mapTree (G y) (P.bob y)) (extend a)
      (inputs (mapTree (F x) (P.alice x)) (extend a)))=_
  rw [mapTree_input,mapTree_translate]
  rfl

lemma relabel_cell {D E:Type}[DecidableEq D][DecidableEq E]{n:ℕ}
    (P:RawProtocol n D)(F G:Bool → D≃E)(x y:Bool)(a b:D):
    rawCell (relabel P (fun x => F x) (fun y => G y)) x y (F x a) (G y b)=
      rawCell P x y a b := by
  unfold rawCell
  simp only [relabel_pair,relabel_A,relabel_B,Equiv.apply_eq_iff_eq]

/-- Actual arbitrary 2-by-2 permutation target, without a gauge choice. -/
def tableCell (T:Bool → Bool → Perm C)(x y:Bool)(a b:C):ℝ := 
  if b=T x y a then 1/(Fintype.card C:ℝ) else 0

structure TableRealization (T:Bool → Bool → Perm C)(n:ℕ) where
  K:ℕ
  P:Fin K → RawProtocol n C
  w:Fin K → ℝ
  w_nonneg:∀ k,0 ≤ w k
  w_sum:∑ k,w k=1
  law:∀ x y a b,(∑ k,w k*rawCell (P k) x y a b)=tableCell T x y a b

def monodromy (T:Bool → Bool → Perm C):Perm C := 
  (T false true)⁻¹*(T true true)*(T true false)⁻¹*(T false false)

def gaugeA (T:Bool → Bool → Perm C)(x:Bool):Perm C := (T false false)⁻¹*(T x false)
def gaugeB (T:Bool → Bool → Perm C)(y:Bool):Perm C := (T false y)⁻¹

lemma gauge_identity (T:Bool → Bool → Perm C)(x y:Bool)(a:C):
    gaugeB T y (T x y a)=normalized (monodromy T) x y (gaugeA T x a)  :=  by
  cases x <;> cases y
  · simp [gaugeA,gaugeB,normalized,Perm.mul_apply]
  · simp [gaugeA,gaugeB,normalized,Perm.mul_apply]
  · simp [gaugeA,gaugeB,normalized,Perm.mul_apply]
  · simp [gaugeA,gaugeB,normalized,monodromy,Perm.mul_apply]

lemma gauge_cell (T:Bool → Bool → Perm C)(x y:Bool)(a b:C):
    targetCell (monodromy T) x y (gaugeA T x a) (gaugeB T y b)=
      tableCell T x y a b := by
  unfold targetCell tableCell
  rw [←gauge_identity]
  simp [Equiv.apply_eq_iff_eq]

lemma table_normalized_iff (T:Bool → Bool → Perm C)(n:ℕ):
    Nonempty (TableRealization T n) ↔ Nonempty (FiniteRealization (monodromy T) n)  :=  by
  constructor
  · rintro ⟨h⟩
    refine ⟨⟨h.K,(fun k => relabel (h.P k) (fun x => gaugeA T x) (fun y => gaugeB T y)),
      h.w,h.w_nonneg,h.w_sum,?_⟩⟩
    intro x y a b
    let a' := (gaugeA T x).symm a
    let b' := (gaugeB T y).symm b
    have ha:gaugeA T x a'=a := (gaugeA T x).apply_symm_apply a
    have hb:gaugeB T y b'=b := (gaugeB T y).apply_symm_apply b
    rw [←ha,←hb]
    simp_rw [relabel_cell]
    rw [h.law, gauge_cell]
  · rintro ⟨h⟩
    refine ⟨⟨h.K,(fun k => relabel (h.P k) (fun x => (gaugeA T x).symm)
      (fun y => (gaugeB T y).symm)),h.w,h.w_nonneg,h.w_sum,?_⟩⟩
    intro x y a b
    let a' := gaugeA T x a
    let b' := gaugeB T y b
    have ha:(gaugeA T x).symm a'=a := (gaugeA T x).symm_apply_apply a
    have hb:(gaugeB T y).symm b'=b := (gaugeB T y).symm_apply_apply b
    have hl:∀ k:Fin h.K,rawCell (relabel (h.P k)
        (fun x => (gaugeA T x).symm) (fun y => (gaugeB T y).symm)) x y a b=
        rawCell (h.P k) x y a' b' := by
      intro k
      rw [←ha,←hb]
      rw [relabel_cell]
    simp_rw [hl]
    rw [h.law]
    exact gauge_cell T x y a b

/-- Main complete exact original-table criterion, every finite output
alphabet, arbitrary finite adaptive/crossed binary PR local wirings. -/
theorem finite_two_input_exact_iff (T:Bool → Bool → Perm C):
    (∃ n:ℕ,Nonempty (TableRealization T n)) ↔
      ∃ r:ℕ,Finset.univ.gcd (orbLen (monodromy T))=2^r  :=  by
  rw [←finite_normalized_exact_iff]
  exact exists_congr (table_normalized_iff T)

#print axioms finite_two_input_exact_iff
end FixedPermutation
