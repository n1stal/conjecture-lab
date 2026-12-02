module
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace PureMulti
open Finset Matrix Classical
noncomputable section

def ipEval {R:Type*}[Ring R](x:R):List ℤ→R
| [] => 0
| a::p => (a:R)+x*ipEval x p

def ipAdd : List ℤ→List ℤ→List ℤ
| [], q => q
| p, [] => p
| a::p,b::q => (a+b)::ipAdd p q

def ipScale (a:ℤ) : List ℤ→List ℤ := List.map (a*·)

def ipMul : List ℤ→List ℤ→List ℤ
| [], _ => []
| a::p,q => ipAdd (ipScale a q) (0::ipMul p q)

def ipTrim : List ℤ→List ℤ
| [] => []
| a::p => if a=0 ∧ ipTrim p=[] then [] else a::ipTrim p

theorem ipEval_add {R:Type*}[CommRing R](x:R)(p q:List ℤ) : ipEval x (ipAdd p q)=ipEval x p+ipEval x q := by
  induction p generalizing q with
  | nil => simp [ipAdd,ipEval]
  | cons a p ih => cases q <;> simp [ipAdd,ipEval,ih]; ring

theorem ipEval_scale {R:Type*}[CommRing R](x:R)(a:ℤ)(p:List ℤ) : ipEval x (ipScale a p)=(a:R)*ipEval x p := by
  induction p with
  | nil => simp [ipScale,ipEval]
  | cons b p ih =>
    simp [ipScale,ipEval] at *
    rw [ih];ring

theorem ipEval_mul {R:Type*}[CommRing R](x:R)(p q:List ℤ) : ipEval x (ipMul p q)=ipEval x p*ipEval x q := by
  induction p with
  | nil => simp [ipMul,ipEval]
  | cons a p ih =>
    simp [ipMul,ipEval_add,ipEval_scale,ipEval,ih]
    ring

theorem ipEval_trim {R:Type*}[Ring R](x:R)(p:List ℤ):ipEval x (ipTrim p)=ipEval x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold ipTrim
    split
    · rename_i h
      rw [h.2] at ih
      simp [h.1,ipEval] at ih ⊢
      rw [←ih];simp
    · simp [ipEval,ih]

def ipDot {n:ℕ}(p q:Fin n→List ℤ):List ℤ :=
  (List.ofFn (fun i=>ipMul (p i) (q i))).foldr ipAdd []

theorem ipEval_dot {R:Type*}[CommRing R](x:R){n:ℕ}(p q:Fin n→List ℤ):
    ipEval x (ipDot p q)=∑i:Fin n,ipEval x (p i)*ipEval x (q i) := by
  induction n with
  | zero => simp [ipDot,ipEval]
  | succ n ih =>
    rw [ipDot,List.ofFn_succ,List.foldr_cons,ipEval_add,ipEval_mul,Fin.sum_univ_succ]
    congr 1
    exact ih (p∘Fin.succ) (q∘Fin.succ)

/-- A coefficient-list identity proved by exact integer arithmetic is valid over any commutative ring. -/
theorem ipDot_eq {R:Type*}[CommRing R](x:R){n:ℕ}(p q:Fin n→List ℤ)(r:List ℤ)
    (h:ipTrim (ipDot p q)=ipTrim r):
    (∑i:Fin n,ipEval x (p i)*ipEval x (q i))=ipEval x r := by
  rw [←ipEval_dot,←ipEval_trim x (ipDot p q),h,ipEval_trim]

theorem ipEval_coeff {K:Type*}[Field K](p:List ℤ)(n:ℕ):
    (ipEval (Polynomial.X:Polynomial K) p).coeff n = ((p[n]?.getD 0:ℤ):K) := by
  induction p generalizing n with
  | nil => simp [ipEval]
  | cons a p ih =>
    cases n with
    | zero => simp [ipEval]
    | succ n =>
      simp [ipEval,Polynomial.coeff_X_mul,ih]
      rw [←Polynomial.C_eq_intCast]
      exact Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)
#print axioms ipDot_eq
#print axioms ipEval_coeff
end
end PureMulti
