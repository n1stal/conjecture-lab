module
public import EH1962P5Descriptive
public import EH1962P5Rows
public import EH1962P5Code
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Topology Classical

/-- Countably many auxiliary Boolean variables, with disjoint labels for
the tree inputs, witness rows and the unary slack of each prefix. -/
inductive P5Aux where
  | input (s : List ℕ)
  | witness (r m : ℕ)
  | prefixSlack (s : List ℕ) (i : ℕ)
  deriving DecidableEq

abbrev P5AuxRep := List ℕ ⊕ ((ℕ × ℕ) ⊕ (List ℕ × ℕ))

def P5Aux.toRep : P5Aux → P5AuxRep
  | .input s => .inl s
  | .witness r m => .inr (.inl (r,m))
  | .prefixSlack s i => .inr (.inr (s,i))

def P5Aux.ofRep : P5AuxRep → P5Aux
  | .inl s => .input s
  | .inr (.inl (r,m)) => .witness r m
  | .inr (.inr (s,i)) => .prefixSlack s i

instance : Encodable P5Aux :=
  Encodable.ofLeftInverse P5Aux.toRep P5Aux.ofRep (by intro v; cases v <;> rfl)

def auxIndex (v : P5Aux) : ℕ := auxLabel (Encodable.encode v)

theorem auxIndex_injective : Function.Injective auxIndex :=
  auxLabel_strictMono.injective.comp Encodable.encode_injective

theorem auxIndex_label (v : P5Aux) : PairLabel (auxIndex v) :=
  aux_pairLabel _

theorem auxIndex_not_main (v : P5Aux) (k : ℕ) : ¬ MainAt k (auxIndex v) :=
  aux_not_main _ _

def inputIndex (s : List ℕ) : ℕ := auxIndex (.input s)
def witnessIndex (r m : ℕ) : ℕ := auxIndex (.witness r m)
def slackIndex (s : List ℕ) (i : ℕ) : ℕ := auxIndex (.prefixSlack s i)

def bitInt (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem bitInt_false : bitInt false = 0 := rfl
@[simp] theorem bitInt_true : bitInt true = 1 := rfl

theorem bitInt_nonneg (b : Bool) : 0 ≤ bitInt b := by cases b <;> decide
theorem bitInt_le_one (b : Bool) : bitInt b ≤ 1 := by cases b <;> decide

theorem bitInt_injective : Function.Injective bitInt := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitInt]

@[simp] theorem bitInt_eq_one {b : Bool} : bitInt b = 1 ↔ b = true := by
  cases b <;> simp [bitInt]
@[simp] theorem bitInt_eq_zero {b : Bool} : bitInt b = 0 ↔ b = false := by
  cases b <;> simp [bitInt]

def evalBits (c : ℕ →₀ ℤ) (η : ℕ → Bool) : ℤ :=
  c.sum (fun j z => z * bitInt (η j))

@[simp] theorem evalBits_zero (η : ℕ → Bool) : evalBits 0 η = 0 := by
  simp [evalBits]

@[simp] theorem evalBits_single (η : ℕ → Bool) (j : ℕ) (c : ℤ) :
    evalBits (Finsupp.single j c) η = c * bitInt (η j) := by
  unfold evalBits
  exact Finsupp.sum_single_index (h := fun i z => z * bitInt (η i)) (by simp)

@[simp] theorem evalBits_add (η : ℕ → Bool) (c d : ℕ →₀ ℤ) :
    evalBits (c+d) η = evalBits c η + evalBits d η := by
  unfold evalBits
  exact Finsupp.sum_add_index' (h := fun i z => z * bitInt (η i))
    (fun _ => by simp) (fun _ _ _ => by ring)

@[simp] theorem evalBits_sum {α : Type*} (η : ℕ → Bool) (s : Finset α)
    (c : α → (ℕ →₀ ℤ)) :
    evalBits (∑ i ∈ s, c i) η = ∑ i ∈ s, evalBits (c i) η := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi,ih]

/-- Row types of the finite integer constraints. Invalid geometric tags
are harmless zero equations. -/
inductive P5Equation where
  | root
  | input (s : List ℕ)
  | prefixEq (s : List ℕ)
  | even (k h : ℕ)
  | odd (k h : ℕ)
  deriving DecidableEq

abbrev P5EquationRep := Unit ⊕ (List ℕ ⊕ (List ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))))

def P5Equation.toRep : P5Equation → P5EquationRep
  | .root => .inl ()
  | .input s => .inr (.inl s)
  | .prefixEq s => .inr (.inr (.inl s))
  | .even k h => .inr (.inr (.inr (.inl (k,h))))
  | .odd k h => .inr (.inr (.inr (.inr (k,h))))

def P5Equation.ofRep : P5EquationRep → P5Equation
  | .inl _ => .root
  | .inr (.inl s) => .input s
  | .inr (.inr (.inl s)) => .prefixEq s
  | .inr (.inr (.inr (.inl (k,h)))) => .even k h
  | .inr (.inr (.inr (.inr (k,h)))) => .odd k h

instance : Encodable P5Equation :=
  Encodable.ofLeftInverse P5Equation.toRep P5Equation.ofRep (by intro e; cases e <;> rfl)

def tagCoeff : P5Equation → (ℕ →₀ ℤ)
  | .root => Finsupp.single (inputIndex []) 1
  | .input s => Finsupp.single (inputIndex s) 1
  | .prefixEq s =>
    if s=[] then 0 else
      (∑ i : Fin s.length, Finsupp.single (witnessIndex i.val (s.get i)) 1) +
      Finsupp.single (inputIndex s) (-1) +
      (∑ i : Fin s.length, Finsupp.single (slackIndex s i.val) 1)
  | .even k h =>
    if MainAt k (2*h) then Finsupp.single (2*h) 1 else 0
  | .odd k h =>
    if MainAt k (2*h) then
      Finsupp.single (2*h+1) 1 +
        ∑ r ∈ (Finset.range k).filter (fun r => rowSlot r h),
          ∑ m ∈ Finset.range (k+1), Finsupp.single (witnessIndex r m) 1
    else 0

def tagRhs (e : P5Equation) (T : TreeCode) : ℤ :=
  match e with
  | .root => 1
  | .input s => bitInt (T s)
  | .prefixEq s => if s=[] then 0 else (s.length : ℤ)-1
  | .even k h => if MainAt k (2*h) then 1 else 0
  | .odd k h => if MainAt k (2*h) then 1 else 0

def tagBound (e : P5Equation) : ℕ := (tagRhs e (fun _ => true)).natAbs

theorem tagRhs_bound (e : P5Equation) (T : TreeCode) :
    (tagRhs e T).natAbs ≤ tagBound e := by
  cases e with
  | input s => cases h : T s <;> simp [tagRhs,tagBound,h,bitInt]
  | root => simp [tagRhs,tagBound]
  | prefixEq s => simp [tagRhs,tagBound]
  | even k h => simp [tagRhs,tagBound]
  | odd k h => simp [tagRhs,tagBound]

theorem tagRhs_continuous (e : P5Equation) : Continuous (tagRhs e) := by
  cases e with
  | input s =>
    exact (continuous_of_discreteTopology : Continuous bitInt).comp (continuous_apply s)
  | root => exact continuous_const
  | prefixEq s => exact continuous_const
  | even k h => exact continuous_const
  | odd k h => exact continuous_const

private theorem single_off {j i : ℕ} (hj : ¬ PairLabel j) (hi : PairLabel i) (c : ℤ) :
    Finsupp.single i c j = 0 := by
  have hne : i ≠ j := fun he => hj (he ▸ hi)
  simp [hne]

private theorem finsupp_sum_off {α : Type*} (s : Finset α) (f : α → (ℕ →₀ ℤ))
    (j : ℕ) (h : ∀ i ∈ s, f i j = 0) :
    (∑ i ∈ s, f i) j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finsupp.add_apply,h i (Finset.mem_insert_self _ _)]
    rw [ih (fun x hx => h x (Finset.mem_insert_of_mem hx))]
    simp

theorem tagCoeff_off (e : P5Equation) {j : ℕ} (hj : ¬ PairLabel j) :
    tagCoeff e j = 0 := by
  cases e with
  | root =>
    exact single_off hj (auxIndex_label _) _
  | input s =>
    exact single_off hj (auxIndex_label _) _
  | prefixEq s =>
    simp only [tagCoeff]
    split_ifs with h
    · simp
    · rw [Finsupp.add_apply,Finsupp.add_apply]
      have h₁ : (∑ i : Fin s.length, Finsupp.single (witnessIndex i.val (s.get i)) (1:ℤ)) j = 0 := by
        apply finsupp_sum_off
        intro i _
        exact single_off hj (auxIndex_label _) _
      have h₂ : (∑ i : Fin s.length, Finsupp.single (slackIndex s i.val) (1:ℤ)) j = 0 := by
        apply finsupp_sum_off
        intro i _
        exact single_off hj (auxIndex_label _) _
      have hsingle : Finsupp.single (inputIndex s) (-1:ℤ) j = 0 :=
        single_off hj (auxIndex_label (.input s)) _
      rw [h₁,h₂,hsingle]
      simp
  | even k h =>
    simp only [tagCoeff]
    split_ifs with hh
    · exact single_off hj (main_pairLabel hh) _
    · simp
  | odd k h =>
    simp only [tagCoeff]
    split_ifs with hh
    · rw [Finsupp.add_apply,single_off hj
        (main_pairLabel ((main_pair_iff k h).mp hh))]
      have hs : (∑ r ∈ (Finset.range k).filter (fun r => rowSlot r h),
          ∑ m ∈ Finset.range (k+1), Finsupp.single (witnessIndex r m) (1:ℤ)) j = 0 := by
        apply finsupp_sum_off
        intro r _
        apply finsupp_sum_off
        intro m _
        exact single_off hj (auxIndex_label _) _
      rw [hs]
      simp
    · simp

/-- Enumerate the countable constraint family with exact decoding. -/
def systemCoeff (i : ℕ) : ℕ →₀ ℤ :=
  match Encodable.decode (α := P5Equation) i with
  | none => 0
  | some e => tagCoeff e

def systemRhs (i : ℕ) (T : TreeCode) : ℤ :=
  match Encodable.decode (α := P5Equation) i with
  | none => 0
  | some e => tagRhs e T

def systemBound (i : ℕ) : ℕ :=
  match Encodable.decode (α := P5Equation) i with
  | none => 0
  | some e => tagBound e

theorem systemCoeff_label (i j : ℕ) (h : systemCoeff i j ≠ 0) : PairLabel j := by
  by_contra hj
  apply h
  unfold systemCoeff
  cases he : Encodable.decode (α := P5Equation) i with
  | none => simp
  | some e => exact tagCoeff_off e hj

theorem systemRhs_bound (i : ℕ) (T : TreeCode) :
    (systemRhs i T).natAbs ≤ systemBound i := by
  unfold systemRhs systemBound
  cases he : Encodable.decode (α := P5Equation) i with
  | none => simp
  | some e => exact tagRhs_bound e T

theorem systemRhs_continuous (i : ℕ) : Continuous (systemRhs i) := by
  cases he : Encodable.decode (α := P5Equation) i with
  | none =>
    have hfun : systemRhs i = (fun _ : TreeCode => (0:ℤ)) := by
      funext T
      unfold systemRhs
      rw [he]
    rw [hfun]
    exact continuous_const
  | some e =>
    have hfun : systemRhs i = tagRhs e := by
      funext T
      unfold systemRhs
      rw [he]
    rw [hfun]
    exact tagRhs_continuous e

def EqSatisfied (T : TreeCode) (η : ℕ → Bool) : Prop :=
  ∀ e : P5Equation, evalBits (tagCoeff e) η = tagRhs e T

theorem system_equations_iff (T : TreeCode) (η : ℕ → Bool) :
    (∀ i, (systemCoeff i).sum (fun j c => c * (if η j then 1 else 0)) =
      systemRhs i T) ↔ EqSatisfied T η := by
  constructor
  · intro h e
    specialize h (Encodable.encode e)
    simpa [systemCoeff,systemRhs,Encodable.encodek,evalBits,bitInt] using h
  · intro h i
    cases he : Encodable.decode (α := P5Equation) i with
    | none => simp [systemCoeff,systemRhs,he]
    | some e =>
      simpa [systemCoeff,systemRhs,he,evalBits,bitInt] using h e

end ErdosHanani1962
