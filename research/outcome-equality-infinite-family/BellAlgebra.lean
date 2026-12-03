module
public import BellTreeRunner
public import SmellsCore
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace BellOrdinary
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def bf (x j : Nat) : ZMod 2 := if x.testBit j then 1 else 0
def bi (x j : Nat) : ℤ := if x.testBit j then 1 else 0

theorem bf_xor (x y j : Nat) : bf (x ^^^ y) j = bf x j + bf y j := by
  unfold bf; rw [Nat.testBit_xor]
  cases x.testBit j <;> cases y.testBit j <;> decide

theorem bf_fold (l:List Nat) (j:Nat) : bf (xorL l) j = (l.map (fun k=>bf k j)).sum := by
  induction l with
  | nil=>simp [xorL,bf]
  | cons h t ih=>
    rw [List.map_cons,List.sum_cons]
    change bf (h ^^^ xorL t) j = _
    rw [bf_xor,ih]

theorem bf_grid (f:I→I→Nat) (j:Nat) :
    bf (grid f) j = ∑x, ∑y, bf (f x y) j := by
  unfold grid
  simp only [bf_fold,List.map_ofFn,Function.comp_def,List.sum_ofFn]

def witnessMatrix : Matrix W W ℤ := fun s j =>
  ∑ x : I, ∑ y : I, bi (tab x y (asgA s.val x) (asgB s.val y)) j.val

theorem det_witness_ne (h:∀i:W, stage i.val = 2^i.val) : witnessMatrix.det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  have hm : f.mapMatrix witnessMatrix = 1 := by
    ext i j
    change f (∑x:I,∑y:I, bi (tab x y (asgA i.val x) (asgB i.val y)) j.val) = _
    rw [Matrix.one_apply, map_sum]
    simp only [map_sum]
    have c (x k : Nat) : f (bi x k) = bf x k := by
      by_cases he:x.testBit k = true <;> simp [bi,bf,he,f]
    simp_rw [c]
    rw [←bf_grid (fun x y=>tab x y (asgA i.val x) (asgB i.val y))]
    change bf (stage i.val) j.val = _
    rw [h]
    simp [bf,Nat.testBit_two_pow,Fin.ext_iff]
  intro hz
  have hd:=f.map_det witnessMatrix
  rw [hz,map_zero,hm,Matrix.det_one] at hd
  exact zero_ne_one hd

abbrev Beh := I → I → O → O → ℝ
def deterministic (a b:I→O) : Beh :=
  fun x y u v => if u=a x ∧ v=b y then 1 else 0

theorem eqprob_det (a b:I→O) :
    HLSmells.eqProb (deterministic a b) = HLSmells.det a b := by
  funext x y
  simp only [HLSmells.eqProb,deterministic,HLSmells.det]
  by_cases hk:a x=b y
  · simp [hk]
  · have hn (c:O) : ¬(c=a x ∧ c=b y) := fun h=> hk (h.1.symm.trans h.2)
    simp [hn,hk]

noncomputable def decode (p:Beh) (j:W) : ℝ :=
  ∑x:I,∑y:I,∑a:O,∑b:O,p x y a b * (bi (tab x y a b) j.val :ℝ)

noncomputable def decL : Beh →ₗ[ℝ] (W→ℝ) where
  toFun:=decode
  map_add' p q:=by funext j; simp [decode,add_mul,Finset.sum_add_distrib]
  map_smul' t p:=by
    funext j
    simp [decode,Finset.mul_sum,mul_assoc]

theorem dec_det (a b:I→O) (j:W) : decode (deterministic a b) j =
    ∑x:I,∑y:I,(bi (tab x y (a x) (b y)) j.val : ℝ) := by
  simp only [decode,deterministic]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have aux (c:O) : (∑d:O, (if c=a x ∧ d=b y then (1:ℝ) else 0) *
      (bi (tab x y c d) j.val :ℝ)) =
      if c=a x then (bi (tab x y c (b y)) j.val :ℝ) else 0 := by
    by_cases h:c=a x <;> simp [h,ite_mul]
  simp_rw [aux]
  simp

theorem witness_indep (h:∀i:W, stage i.val = 2^i.val) :
    LinearIndependent ℝ (fun i:W=>deterministic (asgA i.val) (asgB i.val)) := by
  apply LinearIndependent.of_comp decL
  let f:=Int.castRingHom ℝ
  have heq : decL ∘ (fun i:W=>deterministic (asgA i.val) (asgB i.val)) = (f.mapMatrix witnessMatrix).row := by
    funext i j; change decode _ j = f (∑x:I,∑y:I,_)
    rw [dec_det,map_sum]
    simp [f]
  rw [heq]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [← f.map_det]
  change (witnessMatrix.det : ℝ) ≠ 0
  exact_mod_cast det_witness_ne h

end BellOrdinary


