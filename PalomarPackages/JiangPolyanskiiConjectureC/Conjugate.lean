module
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace JiangPolyanskii
open Polynomial Matrix
noncomputable def lambdaMinus : ℝ := (4001 - Real.sqrt 5)/2
noncomputable def lambdaPlus : ℝ := (4001 + Real.sqrt 5)/2

lemma sqrt_five : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt_five_bounds : (2:ℝ)<Real.sqrt 5 ∧ Real.sqrt 5<3 := by
  have hs:0≤Real.sqrt 5:=Real.sqrt_nonneg _
  constructor <;> nlinarith [sqrt_five]

theorem lambda_order : (1999:ℝ)<lambdaMinus ∧ lambdaMinus<lambdaPlus := by
  unfold lambdaMinus lambdaPlus
  constructor <;> linarith [sqrt_five_bounds.1,sqrt_five_bounds.2]

lemma lambdaMinus_quad : lambdaMinus^2=4001*lambdaMinus-4001999 := by
  unfold lambdaMinus
  nlinarith [sqrt_five]
lemma lambdaPlus_quad : lambdaPlus^2=4001*lambdaPlus-4001999 := by
  unfold lambdaPlus
  nlinarith [sqrt_five]

lemma lambdaMinus_irr : Irrational lambdaMinus := by
  have h := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide)
  have h' := h.ratCast_sub (4001:ℚ)
  have h'' := h'.ratCast_mul (show (1/2:ℚ)≠0 by norm_num)
  convert h'' using 1
  norm_num [lambdaMinus]
  ring

-- Express both evaluations through the same rational linear coefficients.
theorem polynomial_pair (p:ℚ[X]) : ∃ a b:ℚ,
    Polynomial.aeval lambdaMinus p=(a:ℝ)+(b:ℝ)*lambdaMinus ∧
    Polynomial.aeval lambdaPlus p=(a:ℝ)+(b:ℝ)*lambdaPlus := by
  induction p using Polynomial.induction_on with
  | C a =>
    exact ⟨a,0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha,hb⟩:=hp
    obtain ⟨c,d,hc,hd⟩:=hq
    refine ⟨a+c,b+d,?_,?_⟩ <;> simp only [map_add,Rat.cast_add]
    · rw [ha,hc]; ring
    · rw [hb,hd]; ring
  | monomial n a ih =>
    obtain ⟨u,v,hu,hv⟩:=ih
    refine ⟨-4001999*v,u+4001*v,?_,?_⟩
    · rw [pow_succ,←mul_assoc,map_mul,hu,aeval_X]
      push_cast
      nlinarith [lambdaMinus_quad,congrArg (fun x:ℝ=>(v:ℝ)*x) lambdaMinus_quad]
    · rw [pow_succ,←mul_assoc,map_mul,hv,aeval_X]
      push_cast
      nlinarith [lambdaPlus_quad,congrArg (fun x:ℝ=>(v:ℝ)*x) lambdaPlus_quad]

theorem rational_root_conjugate (p:ℚ[X]) (h:Polynomial.aeval lambdaMinus p=0) :
    Polynomial.aeval lambdaPlus p=0 := by
  obtain ⟨a,b,ha,hb⟩:=polynomial_pair p
  rw [h] at ha
  have hb0:b=0:=by
    by_contra hn
    have hn':(b:ℝ)≠0:=by exact_mod_cast hn
    apply lambdaMinus_irr
    refine ⟨-a/b,?_⟩
    push_cast
    apply (div_eq_iff hn').mpr
    linarith [ha,mul_comm (b:ℝ) lambdaMinus]
  subst b
  simp at ha hb
  rw [hb,←ha]

theorem rational_matrix_conjugate {V:Type*} [Fintype V] [DecidableEq V]
    (A:Matrix V V ℚ)
    (h:lambdaMinus ∈ spectrum ℝ (A.map (algebraMap ℚ ℝ))) :
    lambdaPlus ∈ spectrum ℝ (A.map (algebraMap ℚ ℝ)) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_map,Polynomial.IsRoot,Polynomial.eval_map] at h ⊢
  change Polynomial.aeval lambdaMinus A.charpoly=0 at h
  change Polynomial.aeval lambdaPlus A.charpoly=0
  exact rational_root_conjugate A.charpoly h

#print axioms rational_matrix_conjugate
end JiangPolyanskii
