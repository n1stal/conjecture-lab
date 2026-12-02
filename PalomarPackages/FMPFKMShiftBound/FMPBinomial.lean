module
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
open Polynomial Finset
namespace FMPAlgebra

noncomputable def chooseP (a : ℤ) (k : ℕ) : ℚ[X] :=
  Ring.choose (X + C (a : ℚ)) k

theorem chooseP_eval (a : ℤ) (k : ℕ) (x : ℚ) :
    (chooseP a k).eval x = Ring.choose (x+a) k := by
  unfold chooseP
  change evalRingHom x (Ring.choose _ _) = _
  rw [Ring.map_choose]
  simp

theorem chooseP_zero (a : ℤ) : chooseP a 0 = 1 := by
  simp [chooseP]

theorem chooseP_pascal (a : ℤ) (k : ℕ) :
    chooseP (a+1) (k+1) = chooseP a k + chooseP a (k+1) := by
  unfold chooseP
  convert Ring.choose_succ_succ (X + C (a:ℚ)) k using 2
  push_cast
  rw [map_add, map_one]
  ring

theorem chooseP_eval_shift (a : ℤ) (k : ℕ) (t : ℚ) :
    (chooseP a k).eval (t+1) = (chooseP (a+1) k).eval t := by
  simp only [chooseP_eval, Int.cast_add, Int.cast_one]
  ring_nf

theorem chooseP_step (a : ℤ) (k : ℕ) :
    C ((k+1:ℕ):ℚ) * chooseP a (k+1) =
      chooseP a k * (X+C ((a-k:ℤ):ℚ)) := by
  have h := Ring.choose_smul_choose (X + C (a:ℚ)) (show k≤k+1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, ← C_eq_natCast] at h
  simp only [Nat.add_sub_cancel_left, Ring.choose_one_right] at h
  unfold chooseP
  convert h using 2; push_cast; simp; ring

theorem chooseP_scaled (k:ℕ) :
    C (k.factorial:ℚ) * chooseP 0 k = descPochhammer ℚ k := by
  induction k with
  | zero => simp [chooseP_zero]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul, mul_comm (C ((k+1:ℕ):ℚ)), mul_assoc,
      chooseP_step, ← mul_assoc, ih, descPochhammer_succ_right]
    congr 1
    push_cast
    simp [sub_eq_add_neg]

theorem chooseP_natDegree (k:ℕ) : (chooseP 0 k).natDegree = k := by
  have h := congrArg natDegree (chooseP_scaled k)
  rw [natDegree_C_mul (by exact_mod_cast Nat.factorial_ne_zero k), descPochhammer_natDegree] at h
  exact h

theorem chooseP_lc (k:ℕ) : (chooseP 0 k).leadingCoeff ≠ 0 := by
  rw [leadingCoeff_ne_zero]
  intro h
  have hh := chooseP_scaled k
  rw [h,mul_zero] at hh
  exact (monic_descPochhammer ℚ k).ne_zero hh.symm

theorem eval_nat_ext {P Q:ℚ[X]} (h:∀ t:ℕ,P.eval (t:ℚ)=Q.eval (t:ℚ)):P=Q := by
  apply eq_of_infinite_eval_eq
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    (by rintro x ⟨t,rfl⟩; exact h t)

def Summation (P Q:ℚ[X]) : Prop := ∀ t:ℕ,
  Q.eval (t:ℚ)=∑ x∈Finset.range t,P.eval (x:ℚ)

theorem summation_choose (a:ℤ) (k:ℕ) :
    Summation (chooseP a k) (chooseP a (k+1)-C ((chooseP a (k+1)).eval 0)) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ← ih, eval_sub, eval_C, Nat.cast_succ, chooseP_eval_shift, chooseP_pascal]
    simp [eval_add]
    ring

theorem summation_sub {P Q A B:ℚ[X]} (hA:Summation P A)(hB:Summation Q B):
    Summation (P-Q) (A-B) := by
  intro t
  rw [eval_sub,hA,hB,← sum_sub_distrib]
  simp

theorem summation_add {P Q A B:ℚ[X]} (hA:Summation P A)(hB:Summation Q B):
    Summation (P+Q) (A+B) := by
  intro t
  rw [eval_add,hA,hB,← sum_add_distrib]
  simp

theorem summation_C_mul {P Q:ℚ[X]} (c:ℚ)(h:Summation P Q):
    Summation (C c*P) (C c*Q) := by
  intro t
  rw [eval_mul,eval_C,h,mul_sum]
  simp

theorem summation_exists (P:ℚ[X]) : ∃ Q,Summation P Q := by
  classical
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hz:P=0
    · subst P; exact ⟨0,by intro t; simp⟩
    let c := P.leadingCoeff / (chooseP 0 n).leadingCoeff
    let R := C c * chooseP 0 n
    have hc:c≠0 := div_ne_zero ((leadingCoeff_ne_zero).2 hz) (chooseP_lc n)
    have hr:R.natDegree=n := by simp [R,natDegree_C_mul hc,chooseP_natDegree]
    have hrc:R.leadingCoeff=P.leadingCoeff := by
      simp [R,c,leadingCoeff_mul,div_mul_cancel₀ _ (chooseP_lc n)]
    have hsumR := summation_C_mul c (summation_choose 0 n)
    by_cases he:P=R
    · exact ⟨_,by simpa only [he] using hsumR⟩
    have hh:(P-R).natDegree<n := by
      have hRn : R ≠ 0 := leadingCoeff_ne_zero.mp (hrc ▸ leadingCoeff_ne_zero.mpr hz)
      have hPR : P-R ≠ 0 := sub_ne_zero.mpr he
      have hd : P.degree = R.degree := by rw [degree_eq_natDegree hz,degree_eq_natDegree hRn,h,hr]
      have hdeg := degree_sub_lt_left hd hz hrc.symm
      rw [degree_eq_natDegree hPR,degree_eq_natDegree hz,h] at hdeg
      exact_mod_cast hdeg
    obtain ⟨Q,hQ⟩ := ih (P-R).natDegree hh (P-R) rfl
    refine ⟨Q+C c*(chooseP 0 (n+1)-C ((chooseP 0 (n+1)).eval 0)),?_⟩
    have heq:P-R+R=P := by ring
    exact heq ▸ summation_add hQ hsumR

noncomputable def sumPoly (P:ℚ[X]) : ℚ[X] := Classical.choose (summation_exists P)

theorem sumPoly_eval (P:ℚ[X]) (t:ℕ):
    (sumPoly P).eval (t:ℚ)=∑x∈Finset.range t,P.eval (x:ℚ) :=
  Classical.choose_spec (summation_exists P) t

theorem sumPoly_unique {P Q:ℚ[X]} (h:Summation P Q):sumPoly P=Q := by
  apply eval_nat_ext
  intro t
  rw [sumPoly_eval,h]

theorem sumPoly_chooseP (a:ℤ) (k:ℕ):sumPoly (chooseP a k)=
    chooseP a (k+1)-C ((chooseP a (k+1)).eval 0) :=
  sumPoly_unique (summation_choose a k)

theorem sumPoly_add (P Q:ℚ[X]):sumPoly (P+Q)=sumPoly P+sumPoly Q :=
  sumPoly_unique (summation_add (sumPoly_eval P) (sumPoly_eval Q))

theorem sumPoly_sub (P Q:ℚ[X]):sumPoly (P-Q)=sumPoly P-sumPoly Q :=
  sumPoly_unique (summation_sub (sumPoly_eval P) (sumPoly_eval Q))

theorem sumPoly_C_mul (c:ℚ)(P:ℚ[X]):sumPoly (C c*P)=C c*sumPoly P :=
  sumPoly_unique (summation_C_mul c (sumPoly_eval P))

noncomputable def linSum (P:ℚ[X]):ℚ := (sumPoly P).coeff 1

theorem linSum_chooseP (a:ℤ)(k:ℕ):linSum (chooseP a k) = (chooseP a (k+1)).coeff 1 := by
  simp [linSum,sumPoly_chooseP]

theorem chooseP_const (a k:ℕ) : (chooseP (a:ℤ) k).coeff 0 = (a.choose k:ℚ) := by
  rw [coeff_zero_eq_eval_zero,chooseP_eval]
  simp [Ring.choose_natCast]

theorem chooseP_linear_step (a:ℤ)(k:ℕ) :
    (k+1:ℚ)*(chooseP a (k+1)).coeff 1 =
    (chooseP a k).coeff 0 + (a-k:ℚ)*(chooseP a k).coeff 1 := by
  have h := congrArg (fun P:ℚ[X] => P.coeff 1) (chooseP_step a k)
  simp only [coeff_C_mul,mul_add,coeff_add,coeff_mul_X,coeff_mul_C,Nat.cast_add,Nat.cast_one,
    Int.cast_sub,Int.cast_natCast] at h
  linarith

theorem chooseP_linear_root (a h:ℕ) :
    (chooseP (a:ℤ) (a+h+1)).coeff 1 =
    (-1:ℚ)^h * (a.factorial:ℚ)*(h.factorial:ℚ)/(a+h+1).factorial := by
  induction h with
  | zero =>
    have he := chooseP_linear_step (a:ℤ) a
    rw [chooseP_const,Nat.choose_self] at he
    push_cast at he
    simp at he
    simp only [Nat.add_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one]
    rw [Nat.factorial_succ,Nat.cast_mul]
    push_cast
    have hf : (a.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero a
    have ha : (a:ℚ)+1≠0 := by positivity
    field_simp
    nlinarith [he]
  | succ h ih =>
    have he := chooseP_linear_step (a:ℤ) (a+h+1)
    rw [chooseP_const,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_add,ih] at he
    rw [show a+(h+1)+1=a+h+1+1 by omega]
    rw [pow_succ,Nat.factorial_succ h,Nat.factorial_succ (a+h+1)]
    have hf : ((a+h+1).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (a+h+1)
    push_cast at he ⊢
    have ha : (a:ℚ)+(h:ℚ)+1+1≠0 := by positivity
    field_simp at he ⊢
    nlinarith [he]

theorem linSum_choose_root (a h:ℕ) :
    linSum (chooseP (a:ℤ) (a+h)) =
    (-1:ℚ)^h * (a.factorial:ℚ)*(h.factorial:ℚ)/(a+h+1).factorial := by
  rw [linSum_chooseP,chooseP_linear_root]

#print axioms summation_exists
#print axioms chooseP_linear_root
end FMPAlgebra
