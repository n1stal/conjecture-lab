module
public import PhysicalJoint
public import LagrangeWeights
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace C19
noncomputable section
open Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option maxHeartbeats 500000

def radixCode : (h : ℕ) → Hidden h → ℕ
  | 0, _ => 0
  | h+1, a => radixCode h (Fin.tail a) + 4^h * (a 0).val

theorem radixCode_lt (h : ℕ) (a : Hidden h) : radixCode h a < 4^h := by
  induction h with
  | zero => simp [radixCode]
  | succ h ih =>
    rw [radixCode,pow_succ]
    have hh := ih (Fin.tail a)
    have ha : (a 0).val < 4 := (a 0).isLt
    calc
      _ < 4^h + 4^h * (a 0).val := Nat.add_lt_add_right hh _
      _ = 4^h * ((a 0).val+1) := by ring
      _ ≤ 4^h*4 := Nat.mul_le_mul_left _ (by omega)

theorem radixCode_injective (h : ℕ) : Function.Injective (radixCode h) := by
  induction h with
  | zero =>
    intro a b hab
    ext i
    exact Fin.elim0 i
  | succ h ih =>
    intro a b hab
    have hp : 0 < 4^h := by positivity
    have ha := radixCode_lt h (Fin.tail a)
    have hb := radixCode_lt h (Fin.tail b)
    have hd := congrArg (fun k : ℕ => k / 4^h) hab
    simp only [radixCode,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add] at hd
    have htail : radixCode h (Fin.tail a)=radixCode h (Fin.tail b) := by
      simp only [radixCode,hd, Nat.add_right_cancel_iff] at hab
      exact hab
    have ht := ih htail
    funext i
    refine Fin.cases ?_ (fun j => congrFun ht j) i
    exact Fin.eq_of_val_eq hd

def gapExponent (h c : ℕ) (a : Hidden (h+1)) : ℕ :=
  if radixCode (h+1) a < c*4^h then radixCode (h+1) a
  else radixCode (h+1) a+1

def lastExponent (L c : ℕ) (j : PIdx) : ℕ :=
  L*j.val + if j.val<c then 0 else 1

theorem gapExponent_split (h c : ℕ) (a : Hidden (h+1)) :
    gapExponent h c a = radixCode h (Fin.tail a)+lastExponent (4^h) c (a 0) := by
  have ha := radixCode_lt h (Fin.tail a)
  by_cases hc : (a 0).val<c
  · have hlt : radixCode (h+1) a < c*4^h := by
      rw [radixCode]
      calc
        _ < 4^h + 4^h*(a 0).val := Nat.add_lt_add_right ha _
        _ = ((a 0).val+1)*4^h := by ring
        _ ≤ c*4^h := Nat.mul_le_mul_right _ (by omega)
    simp only [gapExponent,hlt,ite_true,lastExponent,hc,add_zero]
    rw [radixCode]
  · have hle : c*4^h ≤ radixCode (h+1) a := by
      rw [radixCode]
      calc
        _ ≤ (a 0).val*4^h := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by rw [Nat.mul_comm]; omega
    simp only [gapExponent,not_lt.mpr hle,ite_false,lastExponent,hc]
    rw [radixCode,Nat.add_assoc]

theorem gapExponent_mem (h c : ℕ) (hc : c≤4) (a : Hidden (h+1)) :
    gapExponent h c a ∈ gapSet (4*4^h) (c*4^h) := by
  have hlt := radixCode_lt (h+1) a
  rw [pow_succ,Nat.mul_comm (4^h) 4] at hlt
  unfold gapExponent gapSet
  simp only [Finset.mem_erase,Finset.mem_range]
  split_ifs <;> omega

theorem gapExponent_injective (h c : ℕ) : Function.Injective (gapExponent h c) := by
  intro a b he
  apply radixCode_injective (h+1)
  unfold gapExponent at he
  split_ifs at he <;> omega

def gapEquiv (h c : ℕ) (hc : c≤4) :
    Hidden (h+1) ≃ ↥(gapSet (4*4^h) (c*4^h)) :=
  Equiv.ofBijective (fun a => ⟨gapExponent h c a,gapExponent_mem h c hc a⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun a b he => gapExponent_injective h c (congrArg Subtype.val he),?_⟩
    rw [Fintype.card_coe,gapSet_card _ _ (Nat.mul_le_mul_right _ hc)]
    simp [Hidden,PIdx,Fintype.card_fun,pow_succ,Nat.mul_comm])

@[simp] theorem gapEquiv_val (h c : ℕ) (hc : c≤4) (a : Hidden (h+1)) :
    (gapEquiv h c hc a).val = gapExponent h c a := rfl

def commonExponents : (h : ℕ) → Fin h → PIdx → ℕ
  | 0 => Fin.elim0
  | h+1 => Fin.cons (fun j => 4^h*j.val) (commonExponents h)

theorem commonExponents_sum (h : ℕ) (a : Hidden h) :
    (∑ i, commonExponents h i (a i)) = radixCode h a := by
  induction h with
  | zero => simp [radixCode]
  | succ h ih =>
    rw [Fin.sum_univ_succ,radixCode]
    simp only [commonExponents,Fin.cons_zero,Fin.cons_succ]
    rw [← ih (Fin.tail a)]
    simp [Fin.tail,Nat.add_comm]

def localExponents (h c : ℕ) : Fin (h+1) → PIdx → ℕ :=
  Fin.cons (lastExponent (4^h) c) (commonExponents h)

theorem localExponents_sum (h c : ℕ) (a : Hidden (h+1)) :
    (∑ i, localExponents h c i (a i)) = gapExponent h c a := by
  rw [Fin.sum_univ_succ,gapExponent_split]
  simp only [localExponents,Fin.cons_zero,Fin.cons_succ,Nat.add_comm]
  rw [← commonExponents_sum h (Fin.tail a)]
  rfl

#print axioms gapEquiv
#print axioms localExponents_sum
end
end C19
