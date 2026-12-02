module
public import GadgetGraph
@[expose] public section
namespace ChromaticSpectrum
open Polynomial
open scoped BigOperators

noncomputable def completePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => completePoly n * (X-C (n:ℝ))

theorem complete_eval (n q : ℕ) : (completePoly n).eval (q:ℝ) = (q.descFactorial n:ℝ) := by
  induction n with
  | zero => simp [completePoly]
  | succ n ih =>
    rw [completePoly,Polynomial.eval_mul,ih,Nat.descFactorial_succ,Nat.cast_mul]
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    by_cases hn : n≤q
    · rw [Nat.cast_sub hn]
      ring
    · have hzero : q.descFactorial n=0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hzero]

theorem complete_nonzero (n : ℕ) (x : ℝ) (hx : x<0) :
    (completePoly n).eval x≠0 := by
  induction n with
  | zero => simp [completePoly]
  | succ n ih =>
    rw [completePoly,Polynomial.eval_mul]
    apply mul_ne_zero ih
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    have hn : (0:ℝ)≤(n:ℝ) := by positivity
    linarith

noncomputable def pairPoly {k : ℕ} (A B : Finset (Fin k)) : Polynomial ℝ :=
  (X-C (A.card:ℝ))*(X-C (B.card:ℝ))-(X-C ((A∪B).card:ℝ))

noncomputable def gadgetPoly {k t : ℕ} (w : ℕ) (N : Neighborhoods k t) : Polynomial ℝ :=
  completePoly k * (∏ j:Fin t, pairPoly (N j false) (N j true))* X^w

theorem pairPoly_eval {k : ℕ} (A B : Finset (Fin k)) (x : ℝ) :
    (pairPoly A B).eval x =
      (x-A.card)*(x-B.card)-(x-(A∪B).card) := by simp [pairPoly]

theorem gadget_count (k t w q : ℕ) (N : Neighborhoods k t) :
    (gadgetPoly w N).eval (q:ℝ) = (Nat.card (ProperColor (gadgetGraph w N) q):ℝ) := by
  classical
  rw [Nat.card_congr (gadgetColorEquiv k t w q N),Nat.card_sigma,Nat.cast_sum]
  simp only [Nat.card_prod,Nat.cast_mul,Nat.card_pi,Nat.cast_prod,Nat.card_fin,pair_choice_count]
  simp [gadgetPoly,complete_eval,pairPoly_eval,Polynomial.eval_prod]
  ring

theorem gadget_chromatic {k t : ℕ} (w : ℕ) (N : Neighborhoods k t) :
    IsChromatic (gadgetGraph w N) (gadgetPoly w N) :=
  fun q=>gadget_count k t w q N

def pairValue {k : ℕ} (d : ℕ) (A B : Finset (Fin k)) : ℕ :=
  (d+A.card)*(d+B.card)+(d+(A∪B).card)

theorem pairPoly_negative {k : ℕ} (d : ℕ) (A B : Finset (Fin k)) :
    (pairPoly A B).eval (-(d:ℝ))=(pairValue d A B:ℝ) := by
  simp [pairValue,pairPoly_eval]
  ring

theorem gadget_negative {k t : ℕ} (w d : ℕ) (N : Neighborhoods k t) :
    (gadgetPoly w N).eval (-(d:ℝ)) =
      ((completePoly k).eval (-(d:ℝ)))*((∏j:Fin t, pairValue d (N j false) (N j true):ℕ):ℝ)*(-(d:ℝ))^w := by
  simp [gadgetPoly,Polynomial.eval_prod,pairPoly_negative,Nat.cast_prod]

theorem gadget_card (k t w : ℕ) : Fintype.card (Vertex k t w)=k+2*t+w := by
  simp
  omega

theorem gadget_spectrum {k t : ℕ} (w d : ℕ) (N : Neighborhoods k t) :
    (gadgetPoly w N).eval (-(d:ℝ)) ∈ spectrum (k+2*t+w) d :=
  spectrum_member (gadgetGraph w N) (gadgetPoly w N) (gadget_chromatic w N) _ _ (gadget_card k t w)

end ChromaticSpectrum
