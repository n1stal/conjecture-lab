module
public import LogDerivative
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section
namespace ChromaticLog
open Polynomial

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

def completeColorEquiv {V : Type*} (q : ℕ) :
    ProperColor (⊤:SimpleGraph V) q ≃ (V ↪ Fin q) where
  toFun c := ⟨c.val,fun u v h => by
    by_contra hne
    exact c.property u v hne h⟩
  invFun c := ⟨c,fun u v h he => h (c.injective he)⟩
  left_inv c := Subtype.ext rfl
  right_inv c := Function.Embedding.ext (fun _ => rfl)

theorem complete_chromatic {V : Type*} [Fintype V] :
    IsChromatic (⊤:SimpleGraph V) (completePoly (Fintype.card V)) := by
  classical
  intro q
  rw [complete_eval,Nat.card_congr (completeColorEquiv q),Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin]

noncomputable def logCurv (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  (P.derivative.derivative.eval x*P.eval x-(P.derivative.eval x)^2)/(P.eval x)^2

theorem curv_mul (P Q : Polynomial ℝ) (x : ℝ) (hp : P.eval x≠0) (hq : Q.eval x≠0) :
    logCurv (P*Q) x = logCurv P x + logCurv Q x := by
  simp [logCurv,Polynomial.derivative_mul,Polynomial.derivative_add]
  field_simp
  ring

theorem curv_linear (a x : ℝ) (_h : x≠a) :
    logCurv (X-C a) x = -1/(x-a)^2 := by
  simp [logCurv,Polynomial.derivative_sub]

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

theorem complete_curv_nonpos (n : ℕ) (x : ℝ) (hx : x<0) :
    logCurv (completePoly n) x≤0 := by
  induction n with
  | zero => simp [completePoly,logCurv]
  | succ n ih =>
    have hn : (0:ℝ)≤(n:ℝ) := by positivity
    have he : x≠(n:ℝ) := by linarith
    rw [completePoly,curv_mul _ _ _ (complete_nonzero n x hx) (by simpa using sub_ne_zero.mpr he),curv_linear _ _ he]
    have hpos : 0<(x-(n:ℝ))^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    have hneg : (-1:ℝ)/(x-(n:ℝ))^2<0 := div_neg_of_neg_of_pos (by norm_num) hpos
    linarith

theorem complete_log_neg (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x<0) :
    iteratedDeriv 2 (fun t=>Real.log ((-1:ℝ)^n*(completePoly n).eval t)) x<0 := by
  rw [log_poly_signed_second _ _ _ (complete_nonzero n x hx) (pow_ne_zero _ (by norm_num))]
  change logCurv (completePoly n) x<0
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hk : (0:ℝ)≤(k:ℝ) := by positivity
  have he : x≠(k:ℝ) := by linarith
  rw [completePoly,curv_mul _ _ _ (complete_nonzero k x hx) (by simpa using sub_ne_zero.mpr he),curv_linear _ _ he]
  have hi := complete_curv_nonpos k x hx
  have hpos : 0<(x-(k:ℝ))^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  have hneg : (-1:ℝ)/(x-(k:ℝ))^2<0 := div_neg_of_neg_of_pos (by norm_num) hpos
  linarith

theorem complete_signed_pos (n : ℕ) (x : ℝ) (hx : x<0) :
    0 < (-1:ℝ)^n*(completePoly n).eval x := by
  induction n with
  | zero => simp [completePoly]
  | succ n ih =>
    rw [pow_succ,completePoly,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    have hneg : x-(n:ℝ)<0 := by
      have : (0:ℝ)≤(n:ℝ) := by positivity
      linarith
    convert mul_pos ih (neg_pos.mpr hneg) using 1; ring

end ChromaticLog
