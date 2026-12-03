module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators Kronecker ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1800000

abbrev Op (I:Type): Type := Matrix I I ℂ
variable {I J A B C D : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def ketProj (v:I→ℂ):Op I:=Matrix.vecMulVec v (star v)
def trR (X:Op I):ℝ:=X.trace.re
def pairing (X Y:Op I):ℝ:=(X*Y).trace.re
def density (X:Op I):Prop:=X.PosSemidef ∧ X.trace=1

def pt (X:Op (A×B)):Op (A×B):=fun i j=>X (i.1,j.2) (j.1,i.2)
@[simp] theorem pt_apply (X:Op (A×B))(i j:A×B):pt X i j=X (i.1,j.2) (j.1,i.2):=rfl
@[simp] theorem pt_pt (X:Op (A×B)):pt (pt X)=X:=by ext ⟨a,b⟩ ⟨c,d⟩;rfl
@[simp] theorem pt_add (X Y:Op (A×B)):pt (X+Y)=pt X+pt Y:=rfl
@[simp] theorem pt_sub (X Y:Op (A×B)):pt (X-Y)=pt X-pt Y:=rfl
@[simp] theorem pt_smul (a:ℂ)(X:Op (A×B)):pt (a • X)=a • pt X:=rfl
@[simp] theorem pt_zero : pt (0:Op (A×B))=0:=rfl
@[simp] theorem pt_one : pt (1:Op (A×B))=1:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [pt_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases ha:a=c <;> by_cases hb:b=d <;> simp_all [eq_comm]
@[simp] theorem trace_pt (X:Op (A×B)):(pt X).trace=X.trace:=by
  unfold Matrix.trace Matrix.diag
  apply sum_congr rfl
  intro ⟨a,b⟩ _;rfl
@[simp] theorem pt_conjTranspose (X:Op (A×B)):pt Xᴴ=(pt X)ᴴ:=by
  ext ⟨a,b⟩ ⟨c,d⟩;rfl

theorem trace_pt_pair (X Y:Op (A×B)):((pt X)*Y).trace=(X*(pt Y)).trace:=by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,pt_apply]
  apply sum_congr rfl
  intro a _
  calc
    (∑ b:B,∑ c:A,∑ d:B,X (a,d) (c,b)*Y (c,d) (a,b)) =
      ∑ c:A,∑ b:B,∑ d:B,X (a,d) (c,b)*Y (c,d) (a,b) := Finset.sum_comm
    _ = ∑ c:A,∑ b:B,∑ d:B,X (a,b) (c,d)*Y (c,b) (a,d) := by
      apply sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem pairing_pt (X Y:Op (A×B)):pairing (pt X) Y=pairing X (pt Y):=by
  unfold pairing;rw[trace_pt_pair]

theorem ketProj_psd (v:I→ℂ):(ketProj v).PosSemidef:=Matrix.posSemidef_vecMulVec_self_star v

theorem psd_traceReal {X:Op I}(h:X.PosSemidef):0≤trR X:=
  (Complex.nonneg_iff.mp h.trace_nonneg).1

theorem trR_add(X Y:Op I):trR (X+Y)=trR X+trR Y:=by simp[trR]
theorem trR_sub(X Y:Op I):trR (X-Y)=trR X-trR Y:=by simp[trR]
theorem trR_smul(t:ℝ)(X:Op I):trR ((t:ℂ) • X)=t*trR X:=by simp[trR,Complex.mul_re]
@[simp] theorem trR_zero:trR (0:Op I)=0:=by simp[trR]
theorem trR_density{X:Op I}(h:density X):trR X=1:=by simp[trR,h.2]

theorem pairing_add_left(X Y Z:Op I):pairing (X+Y) Z=pairing X Z+pairing Y Z:=by simp[pairing,Matrix.add_mul]
theorem pairing_sub_left(X Y Z:Op I):pairing (X-Y) Z=pairing X Z-pairing Y Z:=by simp[pairing,Matrix.sub_mul]
theorem pairing_add_right(X Y Z:Op I):pairing X (Y+Z)=pairing X Y+pairing X Z:=by simp[pairing,Matrix.mul_add]
theorem pairing_sub_right(X Y Z:Op I):pairing X (Y-Z)=pairing X Y-pairing X Z:=by simp[pairing,Matrix.mul_sub]
theorem pairing_smul_left(t:ℝ)(X Y:Op I):pairing ((t:ℂ) • X) Y=t*pairing X Y:=by simp[pairing,Matrix.smul_mul,Complex.mul_re]
theorem pairing_smul_right(t:ℝ)(X Y:Op I):pairing X ((t:ℂ) • Y)=t*pairing X Y:=by simp[pairing,Matrix.mul_smul,Complex.mul_re]
@[simp] theorem pairing_one_left(X:Op I):pairing 1 X=trR X:=by simp[pairing,trR]
@[simp] theorem pairing_one_right(X:Op I):pairing X 1=trR X:=by simp[pairing,trR]
theorem pairing_comm(X Y:Op I):pairing X Y=pairing Y X:=by unfold pairing;rw[Matrix.trace_mul_comm]

theorem psd_pairing {X Y:Op I}(hX:X.PosSemidef)(hY:Y.PosSemidef):0≤pairing X Y:=by
  obtain ⟨R,hR⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have he:(X*Y).trace=(R*Y*Rᴴ).trace:=by
    rw [hR,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Matrix.trace_mul_comm]
  unfold pairing
  rw [he]
  exact (Complex.nonneg_iff.mp (hY.mul_mul_conjTranspose_same R).trace_nonneg).1

theorem psd_smul_real {X:Op I}(h:X.PosSemidef){t:ℝ}(ht:0≤t):((t:ℂ) • X).PosSemidef:=
  h.smul (Complex.nonneg_iff.mpr ⟨ht,by simp⟩)

def effect (X:Op I):Prop:=X.PosSemidef ∧ (1-X).PosSemidef
def bounded (X:Op I)(c:ℝ):Prop:=(((c:ℂ) • (1:Op I))-X).PosSemidef ∧
  (((c:ℂ) • (1:Op I))+X).PosSemidef

def budget (X:Op I)(c:ℝ):Prop:=∃ P Q:Op I,P.PosSemidef ∧ Q.PosSemidef ∧ X=P-Q ∧ trR P+trR Q≤c

theorem psd_budget {X:Op I}(hx:X.PosSemidef)(t:ℝ)(ht:trR X≤t):budget X t:=by
  refine ⟨X,0,hx,Matrix.PosSemidef.zero,by simp,?_⟩
  simpa using ht

theorem budget_pair_le {X S:Op I}{c:ℝ}(hx:budget X c)(hs:bounded S 1):pairing S X≤c:=by
  obtain ⟨P,Q,hP,hQ,rfl,hc⟩:=hx
  have hp:=psd_pairing (by simpa using hs.1) hP
  have hq:=psd_pairing (by simpa using hs.2) hQ
  rw[pairing_sub_left,pairing_one_left] at hp
  rw[pairing_add_left,pairing_one_left] at hq
  rw[pairing_sub_right]
  linarith

theorem effect_pair_le {X S:Op I}(hx:density X)(hs:effect S):pairing S X≤1:=by
  have h:=psd_pairing hs.2 hx.1
  rw[pairing_sub_left,pairing_one_left,trR_density hx] at h
  linarith

#print axioms budget_pair_le
#print axioms effect_pair_le
#print axioms trace_pt_pair
end
end PlatypusPPT
