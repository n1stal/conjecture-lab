module
public import RevBitGates
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
namespace MassProduction
open RevBitGates

theorem testBit_value_mod (x w:ℕ) : keyValue (Nat.testBit x) w=x%2^w := by
  induction w with
  | zero => simp [keyValue,Nat.mod_one]
  | succ w ih =>
    rw [keyValue,ih,pow_succ,Nat.testBit_eq_decide_div_mod_eq]
    have he := Nat.mod_add_div (x%(2^w*2)) (2^w)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at he
    have hlt : x/2^w%2<2 := Nat.mod_lt _ (by decide)
    by_cases h:x/2^w%2=1
    · simp [h] at he ⊢
      exact he
    · have hz:x/2^w%2=0 := by omega
      simp [hz] at he ⊢
      exact he

theorem testBit_value (x w:ℕ) (h:x<2^w) : keyValue (Nat.testBit x) w=x := by
  rw [testBit_value_mod,Nat.mod_eq_of_lt h]

theorem keyValue_testBit (a:ℕ→Bool) (w i:ℕ) (hi:i<w) :
    Nat.testBit (keyValue a w) i=a i := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [keyValue]
    by_cases h:i=w
    · subst i
      have hz:=Nat.testBit_lt_two_pow (keyValue_lt a w)
      cases hb:a w
      · simp [hz]
      · simp only [ite_true,Nat.add_comm (keyValue a w),Nat.testBit_two_pow_add_eq,hz,Bool.not_false]
    · have hiw:i<w := by omega
      cases hb:a w
      · simp [ih hiw]
      · simp only [ite_true,Nat.add_comm (keyValue a w),Nat.testBit_two_pow_add_gt hiw]
        exact ih hiw

def extendBits {w:ℕ} (x:Fin w→Bool) (i:ℕ) : Bool :=
  if h:i<w then x ⟨i,h⟩ else false

def wordValue {w:ℕ} (x:Fin w→Bool) : Fin (2^w) :=
  ⟨keyValue (extendBits x) w,keyValue_lt _ _⟩

def valueWord {w:ℕ} (a:Fin (2^w)) : Fin w→Bool := fun i=>a.val.testBit i.val

theorem extendBits_testBit {w:ℕ} (x:Fin w→Bool) (i:Fin w) :
    Nat.testBit (wordValue x).val i.val = x i := by
  rw [wordValue,keyValue_testBit _ _ _ i.isLt]
  simp [extendBits,i.isLt]

theorem keyValue_congr (a b:ℕ→Bool) (w:ℕ) (h:∀i<w,a i=b i) :
    keyValue a w=keyValue b w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [keyValue,keyValue,ih (fun i hi=>h i (by omega)),h w (by omega)]

def wordEquiv (w:ℕ) : (Fin w→Bool) ≃ Fin (2^w) where
  toFun := wordValue
  invFun := valueWord
  left_inv x := by funext i;exact extendBits_testBit x i
  right_inv a := by
    apply Fin.ext
    change keyValue (extendBits (valueWord a)) w=a.val
    rw [keyValue_congr _ (Nat.testBit a.val) _ (by intro i hi;simp [extendBits,valueWord,hi])]
    exact testBit_value a.val w a.isLt

theorem keyValue_sum (a:ℕ→Bool) (w:ℕ) :
    keyValue a w=∑ i:Fin w, if a i.val then 2^i.val else 0 := by
  induction w with
  | zero => simp [keyValue]
  | succ w ih => rw [keyValue,ih,Fin.sum_univ_castSucc];rfl

#print axioms wordEquiv
end MassProduction
