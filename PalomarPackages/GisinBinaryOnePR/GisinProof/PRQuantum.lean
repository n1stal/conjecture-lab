module
public import GisinProof.PRGeometry
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
noncomputable section

open scoped BigOperators Matrix
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

@[ext] structure Vec3 where
  x:ℝ
  y:ℝ
  z:ℝ
  unit:x^2+y^2+z^2=1

def neg3 (x:Vec3) : Vec3 := ⟨-x.x,-x.y,-x.z,by nlinarith [x.unit]⟩
def pole3 : Vec3 := ⟨0,0,1,by norm_num⟩
def signR (b:Bool) : ℝ := if b then 1 else -1

/-- Actual complex two-outcome qubit projectors (I+a x·sigma)/2. -/
def pauliProj (x:Vec3) (a:Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    if i=0 then
      if j=0 then ⟨(1+signR a*x.z)/2,0⟩
      else ⟨signR a*x.x/2,-(signR a*x.y/2)⟩
    else
      if j=0 then ⟨signR a*x.x/2,signR a*x.y/2⟩
      else ⟨(1-signR a*x.z)/2,0⟩

theorem proj_hermitian (x:Vec3) (a:Bool) :
    (pauliProj x a)ᴴ=pauliProj x a := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases a <;>
    apply Complex.ext <;>
    simp [pauliProj,signR,Matrix.conjTranspose_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.star_def] <;> ring

theorem proj_idempotent (x:Vec3) (a:Bool) :
    pauliProj x a * pauliProj x a = pauliProj x a := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases a <;>
    apply Complex.ext <;>
    simp [pauliProj,signR,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
      Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>
    nlinarith [x.unit]

theorem proj_complete (x:Vec3) :
    pauliProj x true + pauliProj x false = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [pauliProj,signR,Matrix.one_apply,Matrix.add_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring

/-- Unnormalized Schmidt ket |00>+q|11>. Born expectation below divides by
    its exact squared norm, equivalently uses the normalized pure ket. -/
def ket (q:ℝ) (i j:Fin 2) : ℂ :=
  if i=0 ∧ j=0 then 1 else if i=1 ∧ j=1 then (q:ℂ) else 0

theorem ket_norm (q:ℝ) :
    ∑ i:Fin 2,∑ j:Fin 2,Complex.normSq (ket q i j) = 1+q^2 := by
  simp [ket,Fin.sum_univ_two,Complex.normSq_apply] <;> ring

def Born (q:ℝ) (x y:Vec3) (a b:Bool) : ℝ :=
  (∑ i:Fin 2,∑ j:Fin 2,∑ k:Fin 2,∑ l:Fin 2,
    star (ket q i j)*pauliProj x a i k*pauliProj y b j l*ket q k l).re /
    (1+q^2)

def bornFormula (q:ℝ) (x y:Vec3) (a b:Bool) : ℝ :=
  (1+signR a*bias q*x.z+signR b*bias q*y.z+
    signR a*signR b*(trans q*x.x*y.x-trans q*x.y*y.y+x.z*y.z))/4

theorem born_formula (q:ℝ) (x y:Vec3) (a b:Bool) :
    Born q x y a b=bornFormula q x y a b := by
  cases a <;> cases b <;>
    simp [Born,bornFormula,ket,pauliProj,signR,bias,trans,
      Fin.sum_univ_two,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
      Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>
    field_simp <;> ring

theorem formula_swap (q:ℝ) (x y:Vec3) (a b:Bool) :
    bornFormula q x y a b=bornFormula q y x b a := by
  unfold bornFormula
  ring

theorem formula_neg_left (q:ℝ) (x y:Vec3) (a b:Bool) :
    bornFormula q (neg3 x) y a b=bornFormula q x y (!a) b := by
  cases a <;> simp [bornFormula,neg3,signR] <;> ring

theorem formula_neg_right (q:ℝ) (x y:Vec3) (a b:Bool) :
    bornFormula q x (neg3 y) a b=bornFormula q x y a (!b) := by
  cases a <;> cases b <;> simp [bornFormula,neg3,signR] <;> ring

theorem formula_pole_minus (q:ℝ) (x:Vec3) :
    bornFormula q x pole3 true false + bornFormula q x pole3 false false=loss q := by
  unfold bornFormula signR pole3 loss
  simp <;> ring

theorem formula_neq (q:ℝ) (x y:Vec3) :
    bornFormula q x y true false + bornFormula q x y false true =
      (1-(trans q*x.x*y.x-trans q*x.y*y.y+x.z*y.z))/2 := by
  unfold bornFormula signR
  simp <;> ring

#print axioms born_formula
#print axioms proj_idempotent
end AllPartialPR
