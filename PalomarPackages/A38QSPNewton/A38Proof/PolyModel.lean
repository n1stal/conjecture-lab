module
public import A38Proof.Physical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.NormNum

@[expose] public section
open Polynomial
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

structure PCoord where
  a : ℝ[X]
  b : ℝ[X]
  c : ℝ[X]

/-- Polynomial coordinates in t=cos(2θ). The actual X-coordinate is sin(2θ) times c. -/
def pW (v:PCoord) : PCoord :=
  ⟨X*v.a-(1-X^2)*v.c,v.b,v.a+X*v.c⟩
def pZ (a:ℝ) (v:PCoord) : PCoord :=
  ⟨C (Real.cos (2*a))*v.a-C (Real.sin (2*a))*v.b,
   C (Real.sin (2*a))*v.a+C (Real.cos (2*a))*v.b,v.c⟩
def pstate : (m:ℕ) → (ℕ→ℝ) → PCoord
  | 0,φ => ⟨C (Real.cos (2*φ 0)), C (Real.sin (2*φ 0)),0⟩
  | m+1,φ => pZ (φ (m+1)) (pW (pstate m φ))

def pEval (θ:ℝ) (v:PCoord) : Coord :=
  ⟨v.a.eval (Real.cos (2*θ)),v.b.eval (Real.cos (2*θ)),
   Real.sin (2*θ)*v.c.eval (Real.cos (2*θ))⟩

theorem pEval_W (θ:ℝ) (v:PCoord) : pEval θ (pW v)=pushW θ (pEval θ v) := by
  have h : 1-Real.cos (2*θ)^2=Real.sin (2*θ)^2 := by nlinarith [Real.sin_sq_add_cos_sq (2*θ)]
  simp only [pEval,pW,pushW,eval_sub,eval_add,eval_mul,eval_one,eval_pow,eval_X,h]
  congr 1 <;> ring

theorem pEval_Z (θ a:ℝ) (v:PCoord) : pEval θ (pZ a v)=pushZ a (pEval θ v) := by
  simp [pEval,pZ,pushZ]

theorem pstate_eval (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) : pEval θ (pstate m φ)=state m θ φ := by
  induction m with
  | zero => simp [pEval,pstate,state]
  | succ m ih => rw [pstate,state,pEval_Z,pEval_W,ih]

theorem response_poly (m:ℕ) (θ:ℝ) (φ:ℕ→ℝ) :
    response m θ φ=(pstate m φ).b.eval (Real.cos (2*θ)) := by
  rw [response_state, ← pstate_eval]
  rfl

private theorem C_mul_nd (a:ℝ) (p:ℝ[X]) :
    (C a * p).natDegree ≤ p.natDegree := by
  exact (natDegree_mul_le).trans (by simp)

private theorem pZ_degree (a:ℝ) (v:PCoord) (m:ℕ)
    (ha:v.a.natDegree≤m) (hb:v.b.natDegree≤m) :
    (pZ a v).a.natDegree≤m ∧ (pZ a v).b.natDegree≤m := by
  constructor
  · simpa [pZ] using natDegree_sub_le_of_le ((C_mul_nd (Real.cos (2*a)) v.a).trans ha) ((C_mul_nd (Real.sin (2*a)) v.b).trans hb)
  · simpa [pZ] using natDegree_add_le_of_le ((C_mul_nd (Real.sin (2*a)) v.a).trans ha) ((C_mul_nd (Real.cos (2*a)) v.b).trans hb)

theorem poly_degree (m:ℕ) (φ:ℕ→ℝ) :
    (pstate m φ).a.natDegree≤m ∧ (pstate m φ).b.natDegree≤m ∧
    (pstate m φ).c.natDegree≤m-1 := by
  induction m with
  | zero => simp [pstate]
  | succ m ih =>
    let v:=pstate m φ
    obtain ⟨ha,hb,hc⟩:=ih
    change v.a.natDegree≤m at ha
    change v.b.natDegree≤m at hb
    change v.c.natDegree≤m-1 at hc
    have hd : ((1-X^2):ℝ[X]).natDegree ≤ 2 := by
      have hpow : ((X:ℝ[X])^2).natDegree ≤ 2 := by
        simp [pow_two]
      exact (natDegree_sub_le _ _).trans (max_le (by simp) hpow)
    have hXa : (X*v.a).natDegree≤m+1 := by
      calc
        _ ≤ X.natDegree + v.a.natDegree := natDegree_mul_le
        _ ≤ m+1 := by simp only [natDegree_X]; omega
    have hWc : ((1-X^2)*v.c).natDegree≤m+1 := by
      cases m with
      | zero => simp [v,pstate]
      | succ k =>
        calc
          _ ≤ ((1-X^2):ℝ[X]).natDegree+v.c.natDegree := natDegree_mul_le
          _ ≤ k+1+1 := by omega
    have hWa : (pW v).a.natDegree≤m+1 := by
      simpa [pW] using natDegree_sub_le_of_le hXa hWc
    have hWb : (pW v).b.natDegree≤m+1 := by exact hb.trans (by omega)
    have hXc : (X*v.c).natDegree≤m := by
      cases m with
      | zero => simp [v,pstate]
      | succ k =>
        calc
          _ ≤ X.natDegree+v.c.natDegree := natDegree_mul_le
          _ ≤ k+1 := by simp only [natDegree_X]; omega
    have hWc' : (pW v).c.natDegree≤m := by
      simpa [pW] using natDegree_add_le_of_le ha hXc
    obtain ⟨hza,hzb⟩:=pZ_degree (φ (m+1)) (pW v) (m+1) hWa hWb
    exact ⟨hza,hzb,by simpa [pstate,pZ,v] using hWc'⟩

#print axioms response_poly
#print axioms poly_degree
end
end A38
