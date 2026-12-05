module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped BigOperators Pointwise Classical

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def oneMask (n : ℕ) : Bits n := fun _ => 1

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bit_univ : (Finset.univ : Finset (ZMod 2)) = {0,1} := by
  ext b
  simpa using bit_cases b

theorem bit_add_one_one : (1 : ZMod 2)+1=0 := by decide

theorem sum_bits {R : Type*} [AddCommMonoid R] (f : ZMod 2 → R) :
    (∑ b, f b) = f 0 + f 1 := by
  rw [bit_univ]
  simp [show (0 : ZMod 2) ≠ 1 by decide]

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits, Fintype.card_pi, ZMod.card]

theorem sum_split {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Bits (n+1) → R) :
    (∑ x, f x) = (∑ z : Bits n, f (Fin.cons 0 z)) + ∑ z : Bits n, f (Fin.cons 1 z) := by
  calc
    (∑ x, f x) = ∑ w : ZMod 2 × Bits n, f (Fin.cons w.1 w.2) := by
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 2))
        (fun w => f (Fin.cons w.1 w.2)) f (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type]; exact sum_bits _

def mean {n : ℕ} (f : Bits n → ℚ) : ℚ := (∑ x, f x) / (2:ℚ)^n

def density {n : ℕ} (F : Finset (Bits n)) : ℚ := (F.card:ℚ)/(2:ℚ)^n

def ind {α : Type*} (P : α → Prop) [DecidablePred P] (x : α) : ℚ :=
  if P x then 1 else 0

theorem mean_const {n : ℕ} (a : ℚ) : mean (fun _ : Bits n => a) = a := by
  simp only [mean, sum_const, card_univ, card_bits, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem mean_add {n : ℕ} (f g : Bits n → ℚ) :
    mean (fun x => f x+g x)=mean f+mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul {n : ℕ} (a : ℚ) (f : Bits n → ℚ) :
    mean (fun x => a*f x)=a*mean f := by
  unfold mean
  rw [←Finset.mul_sum,mul_div_assoc]

theorem mean_sub {n : ℕ} (f g : Bits n → ℚ) :
    mean (fun x => f x-g x)=mean f-mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_mono {n : ℕ} {f g : Bits n → ℚ} (h : ∀ x, f x≤g x) :
    mean f≤mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem mean_nonneg {n : ℕ} {f : Bits n → ℚ} (hf : ∀x, 0≤f x) :
    0≤mean f := by
  rw [← mean_const (n:=n) 0]
  exact mean_mono hf

theorem mean_le_one {n : ℕ} {f : Bits n → ℚ} (hf : ∀x, f x≤1) :
    mean f≤1 := by
  rw [← mean_const (n:=n) 1]
  exact mean_mono hf

theorem mean_split {n : ℕ} (f : Bits (n+1) → ℚ) :
    mean f=(mean (fun z => f (Fin.cons 0 z)) + mean (fun z => f (Fin.cons 1 z)))/2 := by
  unfold mean
  rw [sum_split, pow_succ]
  field_simp

theorem mean_ind {n : ℕ} (P : Bits n → Prop) [DecidablePred P] :
    mean (ind P)=density (Finset.univ.filter P) := by
  unfold mean density
  simp [ind,Finset.sum_boole]

theorem density_nonneg {n : ℕ} (F : Finset (Bits n)) : 0≤density F := by
  unfold density
  positivity

theorem density_le_one {n : ℕ} (F : Finset (Bits n)) : density F≤1 := by
  rw [← show (Finset.univ.filter (fun x => x∈F))=F by ext x; simp, ←mean_ind]
  exact mean_le_one (fun x => by unfold ind; split <;> norm_num)

theorem density_mono {n : ℕ} {F G : Finset (Bits n)} (h : F⊆G) : density F≤density G := by
  unfold density
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)

def noiseMass {n : ℕ} (p : Fin n → ℚ) (y : Bits n) : ℚ :=
  ∏ i, if y i=0 then 1-p i else p i

def noiseEval {n : ℕ} (p : Fin n → ℚ) (f : Bits n → ℚ) (x : Bits n) : ℚ :=
  ∑ y, noiseMass p y * f (x+y)

def probNoise {n : ℕ} (p : Fin n → ℚ) (P : Bits n → Prop) [DecidablePred P] : ℚ :=
  ∑ y, if P y then noiseMass p y else 0

theorem noiseMass_nonneg {n : ℕ} {p : Fin n→ℚ} (hp : ∀i, 0≤p i ∧ p i≤1) (y : Bits n) :
    0≤noiseMass p y := by
  unfold noiseMass
  apply Finset.prod_nonneg
  intro i _
  split <;> linarith [(hp i).1,(hp i).2]

theorem noiseMass_cons {n : ℕ} (q : ℚ) (p : Fin n→ℚ) (b : ZMod 2) (y : Bits n) :
    noiseMass (Fin.cons q p) (Fin.cons b y) =
      (if b=0 then 1-q else q)*noiseMass p y := by
  simp [noiseMass, Fin.prod_univ_succ]

theorem sum_noiseMass_eq_one : ∀ {n : ℕ} (p : Fin n→ℚ), (∑ y, noiseMass p y)=1 := by
  intro n
  induction n with
  | zero =>
    intro p
    simp [noiseMass]
  | succ n ih =>
    intro p
    have hp : Fin.cons (p 0) (Fin.tail p)=p := Fin.cons_self_tail p
    rw [←hp, sum_split]
    simp only [noiseMass_cons, ite_true, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

theorem noiseEval_bounds {n : ℕ} {p : Fin n→ℚ} (hp : ∀i,0≤p i ∧ p i≤1)
    {f : Bits n→ℚ} (hf : ∀x,0≤f x ∧ f x≤1) (x : Bits n) :
    0≤noiseEval p f x ∧ noiseEval p f x≤1 := by
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (noiseMass_nonneg hp y) (hf _).1
  · rw [← sum_noiseMass_eq_one p]
    exact Finset.sum_le_sum (fun y _ => (mul_le_mul_of_nonneg_left (hf _).2 (noiseMass_nonneg hp y)).trans_eq (mul_one _))

theorem probNoise_nonneg {n : ℕ} {p : Fin n→ℚ} (hp : ∀i,0≤p i ∧ p i≤1)
    (P : Bits n→Prop) [DecidablePred P] : 0≤probNoise p P := by
  unfold probNoise
  apply Finset.sum_nonneg
  intro y _
  split
  · exact noiseMass_nonneg hp y
  · rfl

end ErdosSos1986.P2
