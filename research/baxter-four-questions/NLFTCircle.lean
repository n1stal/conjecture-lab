module
public import NLFTSupport
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Matrix
open Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def zpowHom (z:ℂ)(hz:z≠0):Multiplicative ℤ→*ℂ where
  toFun k:=z^k.toAdd
  map_one' := by change z^(0:ℤ)=1;simp
  map_mul' x y := by
    change z^(x.toAdd+y.toAdd)=z^x.toAdd*z^y.toAdd
    exact zpow_add₀ hz _ _

/-- Evaluation of a genuine Laurent polynomial at a nonzero complex
point. The bundled ring hom proves convolution is physical product. -/
def evalHom (z:ℂ)(hz:z≠0):Laurent→+*ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) (zpowHom z hz) (fun _ _=>Commute.all _ _)

def evalL (p:Laurent)(z:ℂ)(hz:z≠0):ℂ := evalHom z hz p

@[simp] theorem eval_zero (z:ℂ)(hz:z≠0):evalL 0 z hz=0:=map_zero _
@[simp] theorem eval_one (z:ℂ)(hz:z≠0):evalL 1 z hz=1:=map_one _
@[simp] theorem eval_add (p q:Laurent)(z:ℂ)(hz:z≠0):
    evalL (p+q) z hz=evalL p z hz+evalL q z hz:=map_add _ _ _
@[simp] theorem eval_sub (p q:Laurent)(z:ℂ)(hz:z≠0):
    evalL (p-q) z hz=evalL p z hz-evalL q z hz:=map_sub _ _ _
@[simp] theorem eval_neg (p:Laurent)(z:ℂ)(hz:z≠0):
    evalL (-p) z hz= -evalL p z hz:=map_neg _ _
@[simp] theorem eval_mul (p q:Laurent)(z:ℂ)(hz:z≠0):
    evalL (p*q) z hz=evalL p z hz*evalL q z hz:=map_mul _ _ _

@[simp] theorem eval_mono (k:ℤ)(c z:ℂ)(hz:z≠0):
    evalL (mono k c) z hz=c*z^k := by
  simp [evalL,evalHom,mono,zpowHom]

@[simp] theorem eval_scalar (c z:ℂ)(hz:z≠0):evalL (scalar c) z hz=c := by simp [scalar]

theorem eval_sum {ι:Type*}(S:Finset ι)(f:ι→Laurent)(z:ℂ)(hz:z≠0):
    evalL (∑ i ∈ S,f i) z hz=∑ i ∈ S,evalL (f i) z hz:=map_sum _ _ _

theorem eval_expand (p:Laurent)(z:ℂ)(hz:z≠0):
    evalL p z hz=∑ k ∈ supp p,coef p k*z^k := by
  calc
    evalL p z hz=evalL (∑ k ∈ supp p,mono k (coef p k)) z hz:=
      congrArg (fun f=>evalL f z hz) (mono_sum p).symm
    _ = _:=by rw [eval_sum];simp_rw [eval_mono]

lemma norm_one_ne_zero {z:ℂ}(hz:‖z‖=1):z≠0:=by intro h;simp [h] at hz

theorem eval_reflect (p:Laurent)(z:ℂ)(hz:‖z‖=1):
    evalL (reflect p) z (norm_one_ne_zero hz)=star (evalL p z (norm_one_ne_zero hz)) := by
  rw [reflect_monos,eval_sum]
  simp_rw [eval_mono]
  rw [eval_expand p]
  change (∑ k ∈ supp p,star (coef p k)*z^(-k))=
    starRingEnd ℂ (∑ k ∈ supp p,coef p k*z^k)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [starRingEnd_apply,star_mul,star_zpow₀]
  have hc:star z=z⁻¹:=(Complex.inv_eq_conj hz).symm
  rw [hc,inv_zpow']
  ring

@[simp] theorem eval_shift (p:Laurent)(k:ℤ)(z:ℂ)(hz:z≠0):
    evalL (shift k p) z hz=z^k*evalL p z hz := by simp [shift]

theorem eval_norm_le (p:Laurent)(z:ℂ)(hz:‖z‖=1):
    ‖evalL p z (norm_one_ne_zero hz)‖≤Wnorm p := by
  rw [eval_expand]
  calc
    _ ≤ ∑ k ∈ supp p,‖coef p k*z^k‖:=norm_sum_le _ _
    _ = _:=by simp [Wnorm,norm_mul,norm_zpow,hz]

/-- Literal physical matrix on the unit circle. -/
def physicalMatrix (s:Mode)(p:LoopPair)(z:ℂ)(hz:‖z‖=1):Matrix (Fin 2) (Fin 2) ℂ :=
  !![evalL p.a z (norm_one_ne_zero hz), evalL p.b z (norm_one_ne_zero hz);
     (signR s:ℂ)*star (evalL p.b z (norm_one_ne_zero hz)),
     star (evalL p.a z (norm_one_ne_zero hz))]

theorem physical_mul (s:Mode)(p q:LoopPair)(z:ℂ)(hz:‖z‖=1):
    physicalMatrix s (pairMul s p q) z hz=
      physicalMatrix s p z hz*physicalMatrix s q z hz := by
  cases s <;>
  ext i j <;>
  fin_cases i <;> fin_cases j <;>
  simp [physicalMatrix,pairMul,Matrix.mul_apply,Fin.sum_univ_two,
    eval_reflect _ z hz,signL,signR,star_mul,star_add] <;> ring

theorem physical_transfer (s:Mode)(k:ℤ)(c z:ℂ)(hz:‖z‖=1):
    physicalMatrix s (transfer s k c) z hz=
      !![(normalizer s c:ℂ), (normalizer s c:ℂ)*c*z^k;
         (signR s:ℂ)*(normalizer s c:ℂ)*star c*z^(-k), (normalizer s c:ℂ)] := by
  have hc:star z=z⁻¹:=(Complex.inv_eq_conj hz).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [physicalMatrix,transfer,star_mul,star_zpow₀,hc,inv_zpow'] <;> ring

theorem physical_pairOne (s:Mode)(z:ℂ)(hz:‖z‖=1):
    physicalMatrix s pairOne z hz=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [physicalMatrix,pairOne,Matrix.one_apply]

theorem physical_finiteProduct (s:Mode)(L:List (ℤ × ℂ))(z:ℂ)(hz:‖z‖=1):
    physicalMatrix s (finiteProduct s L) z hz=
      (L.map fun x=>physicalMatrix s (transfer s x.1 x.2) z hz).prod := by
  induction L with
  | nil => simp [physical_pairOne]
  | cons x L ih =>
    obtain ⟨k,c⟩:=x
    simp [physical_mul,ih]

theorem eval_pairDet (s:Mode)(p:LoopPair)(z:ℂ)(hz:‖z‖=1)
    (h:pairDet s p=1):
    ‖evalL p.a z (norm_one_ne_zero hz)‖^2-
      signR s*‖evalL p.b z (norm_one_ne_zero hz)‖^2=1 := by
  have he:=congrArg (fun f=>evalL f z (norm_one_ne_zero hz)) h
  simp only [pairDet,eval_sub,eval_mul,eval_reflect _ z hz,signL,eval_scalar,eval_one] at he
  have hm (u:ℂ):u*star u=((‖u‖^2:ℝ):ℂ) := by
    change u*(starRingEnd ℂ) u=_
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' u
  rw [hm,mul_assoc,hm] at he
  exact_mod_cast he

theorem eval_compact_norm (p:LoopPair)(z:ℂ)(hz:‖z‖=1)
    (h:pairDet .compact p=1):
    ‖evalL p.a z (norm_one_ne_zero hz)‖^2+
      ‖evalL p.b z (norm_one_ne_zero hz)‖^2=1 := by
  have hh:=eval_pairDet .compact p z hz h
  simp at hh
  linarith

#print axioms eval_expand
#print axioms eval_reflect
#print axioms physical_transfer
#print axioms physical_finiteProduct
#print axioms eval_compact_norm
end BaxterNLFT
end

