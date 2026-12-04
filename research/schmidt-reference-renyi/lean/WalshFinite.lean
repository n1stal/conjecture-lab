module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Finite Walsh transform on the actual n-bit configuration space. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
abbrev H (n : ℕ) := Fin n → ZMod 2
abbrev Bit := ZMod 2
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

/-- The real sign character of the two-element group. -/
def bitChar (b : Bit) : ℝ := if b = 0 then 1 else -1
@[simp] lemma bitChar_zero : bitChar 0 = 1 := by simp [bitChar]
@[simp] lemma bitChar_one : bitChar 1 = -1 := by norm_num [bitChar]
lemma bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma bit_self (b : Bit) : b + b = 0 := by fin_cases b <;> decide
lemma bitChar_add (a b : Bit) : bitChar (a+b)=bitChar a*bitChar b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl
  · simp
  · simp
  · simp
  · rw [bit_self]; norm_num
lemma bitChar_ne_one (b : Bit) (h:b ≠ 0) : bitChar b = -1 := by simp [bitChar,h]
lemma bitChar_abs (b : Bit) : |bitChar b|=1 := by
  rcases bit_cases b with rfl|rfl <;> simp

/-- Dot product in the genuine Boolean vector space. -/
def dot {n : ℕ} (a b : H n) : Bit := ∑ i, a i*b i
def char {n : ℕ} (a x : H n) : ℝ := bitChar (dot a x)
@[simp] lemma dot_zero_right {n} (a:H n) : dot a 0=0 := by simp [dot]
@[simp] lemma dot_zero_left {n} (x:H n) : dot 0 x=0 := by simp [dot]
lemma dot_add_right {n} (a x y:H n) : dot a (x+y)=dot a x+dot a y := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma dot_add_left {n} (a b x:H n) : dot (a+b) x=dot a x+dot b x := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma char_add_right {n} (a x y:H n) : char a (x+y)=char a x*char a y := by
  simp [char,dot_add_right,bitChar_add]
lemma char_add_left {n} (a b x:H n) : char (a+b) x=char a x*char b x := by
  simp [char,dot_add_left,bitChar_add]
@[simp] lemma char_zero_right {n} (a:H n) : char a 0=1 := by simp [char]
@[simp] lemma char_zero_left {n} (a:H n) : char 0 a=1 := by simp [char]
lemma dot_sum_right {n} {ι : Type*} (a:H n)(s:Finset ι)(x:ι→H n):
    dot a (∑ j∈s,x j)=∑ j∈s,dot a (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj,dot_add_right,ih]
lemma bitChar_sum {ι:Type*}(s:Finset ι)(f:ι→Bit):
    bitChar (∑ j∈s,f j)=∏ j∈s,bitChar (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj,bitChar_add,ih]
lemma char_sum {n}{ι:Type*}(a:H n)(s:Finset ι)(f:ι→H n):
    char a (∑ j∈s,f j)=∏ j∈s,char a (f j) := by
  simp only [char,dot_sum_right,bitChar_sum]

lemma h_self {n}(x:H n):x+x=0:=by
  funext i
  exact bit_self (x i)
lemma h_add_flip {n}(x v:H n):(x+v)+v=x:=by rw [add_assoc,h_self,add_zero]

/-- A finite additive character either sums to its cardinality or to zero. -/
lemma signed_sum_zero {G:Type*}[Fintype G][AddGroup G](f:G→Bit)
    (hf:∀ x y,f (x+y)=f x+f y)(z:G)(hz:f z≠0):
    ∑ x:G,bitChar (f x)=0:=by
  classical
  have he : (∑ x:G,bitChar (f (x+z)))=∑ x:G,bitChar (f x) :=
    Equiv.sum_comp (Equiv.addRight z) (fun x=>bitChar (f x))
  have ht : (∑ x:G,bitChar (f (x+z)))= -(∑ x:G,bitChar (f x)) := by
    simp only [hf,bitChar_add,bitChar_ne_one _ hz,mul_neg_one,Finset.sum_neg_distrib]
  linarith
lemma signed_sum_nonneg {G:Type*}[Fintype G][AddGroup G](f:G→Bit)
    (hf:∀ x y,f (x+y)=f x+f y): 0≤∑ x:G,bitChar (f x):=by
  classical
  by_cases h:∀x,f x=0
  · simp [h]
  · push Not at h
    obtain ⟨z,hz⟩:=h
    rw [signed_sum_zero f hf z hz]

/-- Exact character orthogonality, including n=0. -/
lemma char_orthog {n}(x:H n):
    (∑ a:H n,char a x)=if x=0 then (Fintype.card (H n):ℝ) else 0:=by
  classical
  by_cases h:x=0
  · simp [h]
  · rw [ite_eq_right h]
    have hex : ∃i:Fin n,x i≠0 := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    obtain ⟨i,hi⟩:=hex
    let z:H n := fun j=>if j=i then 1 else 0
    have hz:dot z x=x i:=by
      classical
      simp [dot,z,Finset.sum_ite_eq',Finset.sum_ite_eq]
    unfold char
    exact signed_sum_zero (fun a=>dot a x) (fun a b=>dot_add_left a b x) z
      (by rw [hz]; exact hi)

/-- The actual ambiguity/Walsh correlation of Schmidt amplitudes. -/
def walshAF {n}(f:H n→ℝ)(a h:H n):ℝ:=∑ x:H n,f x*f (x+a)*char h x

def powerMoment {n}(f:H n→ℝ)(r:ℕ):ℝ:=∑ a:H n,∑ h:H n,(walshAF f a h)^r

/-- Expansion into actual zero-sum tuples; no sign or positivity assumptions. -/
theorem moment_expand {n}(f:H n→ℝ)(r:ℕ):
    powerMoment f r=(Fintype.card (H n):ℝ)*
      (∑ a:H n,∑ X:Fin r→H n,if (∑ j,X j)=0 then
        ∏ j,f (X j)*f (X j+a) else 0):=by
  classical
  unfold powerMoment walshAF
  simp_rw [Fintype.sum_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp_rw [Finset.prod_mul_distrib]
  simp_rw [← char_sum]
  rw [← Finset.mul_sum,char_orthog]
  by_cases hx:(∑ j,X j)=0 <;> simp [hx,mul_comm]

#print axioms char_orthog
#print axioms moment_expand
end E27
end
