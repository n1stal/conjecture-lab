module
public import PlatypusCore
import Mathlib.Tactic.FieldSimp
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
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000

variable {I J A B C D : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def groupWires : ((A×C)×(B×D)) ≃ ((A×B)×(C×D)) where
  toFun p:=((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p:=((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv := by rintro ⟨⟨a,c⟩,b,d⟩;rfl
  right_inv := by rintro ⟨⟨a,b⟩,c,d⟩;rfl

def btensor (X:Op (A×B))(Y:Op (C×D)):Op ((A×C)×(B×D)):=
  (X ⊗ₖ Y).submatrix (groupWires : ((A×C)×(B×D)) ≃ ((A×B)×(C×D))) groupWires
@[simp] theorem btensor_apply (X:Op (A×B))(Y:Op (C×D))(p q:(A×C)×(B×D)):
    btensor X Y p q=X (p.1.1,p.2.1) (q.1.1,q.2.1)*Y (p.1.2,p.2.2) (q.1.2,q.2.2):=rfl

theorem btensor_psd {X:Op (A×B)}{Y:Op (C×D)}(hX:X.PosSemidef)(hY:Y.PosSemidef):
    (btensor X Y).PosSemidef:=(hX.kronecker hY).submatrix groupWires
@[simp] theorem btensor_one:btensor (1:Op (A×B)) (1:Op (C×D))=1:=by
  unfold btensor
  rw[Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
@[simp] theorem btensor_add_left(X X':Op (A×B))(Y:Op (C×D)):
    btensor (X+X') Y=btensor X Y+btensor X' Y:=by ext i j;simp[add_mul]
@[simp] theorem btensor_sub_left(X X':Op (A×B))(Y:Op (C×D)):
    btensor (X-X') Y=btensor X Y-btensor X' Y:=by ext i j;simp[sub_mul]
@[simp] theorem btensor_add_right(X:Op (A×B))(Y Y':Op (C×D)):
    btensor X (Y+Y')=btensor X Y+btensor X Y':=by ext i j;simp[mul_add]
@[simp] theorem btensor_sub_right(X:Op (A×B))(Y Y':Op (C×D)):
    btensor X (Y-Y')=btensor X Y-btensor X Y':=by ext i j;simp[mul_sub]
@[simp] theorem btensor_smul_left(t:ℂ)(X:Op (A×B))(Y:Op (C×D)):
    btensor (t • X) Y=t • btensor X Y:=by ext i j;simp[mul_assoc]
@[simp] theorem btensor_smul_right(t:ℂ)(X:Op (A×B))(Y:Op (C×D)):
    btensor X (t • Y)=t • btensor X Y:=by ext i j;simp[mul_left_comm]
@[simp] theorem btensor_pt(X:Op (A×B))(Y:Op (C×D)):
    pt (btensor X Y)=btensor (pt X) (pt Y):=by ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩;rfl

theorem trace_btensor(X:Op (A×B))(Y:Op (C×D)):
    (btensor X Y).trace=X.trace*Y.trace:=by
  unfold btensor
  have e:( (X ⊗ₖ Y).submatrix (groupWires : ((A×C)×(B×D)) ≃ ((A×B)×(C×D))) groupWires).trace=
      (X ⊗ₖ Y).trace:=by
    unfold Matrix.trace Matrix.diag
    exact Fintype.sum_equiv groupWires (fun p=>(X ⊗ₖ Y) (groupWires p) (groupWires p))
      (fun p=>(X ⊗ₖ Y) p p) (fun _=>rfl)
  rw[e,Matrix.trace_kronecker]

theorem btensor_mul(X X':Op (A×B))(Y Y':Op (C×D)):
    btensor X Y*btensor X' Y'=btensor (X*X') (Y*Y'):=by
  unfold btensor
  rw[Matrix.submatrix_mul_equiv,Matrix.mul_kronecker_mul]

theorem density_btensor {X:Op (A×B)}{Y:Op (C×D)}(hX:density X)(hY:density Y):density (btensor X Y):=
  ⟨btensor_psd hX.1 hY.1,by rw[trace_btensor,hX.2,hY.2,mul_one]⟩

theorem effect_btensor {X:Op (A×B)}{Y:Op (C×D)}(hX:effect X)(hY:effect Y):effect (btensor X Y):=by
  refine ⟨btensor_psd hX.1 hY.1,?_⟩
  have h: (btensor ((1:Op (A×B))-X) (1:Op (C×D)) + btensor X ((1:Op (C×D))-Y)).PosSemidef:=
    (btensor_psd hX.2 Matrix.PosSemidef.one).add (btensor_psd hX.1 hY.2)
  simpa[add_assoc] using h

theorem bounded_btensor {X:Op (A×B)}{Y:Op (C×D)}{s t:ℝ}(hX:bounded X s)(hY:bounded Y t):
    bounded (btensor X Y) (s*t):=by
  let S:Op (A×B):=(s:ℂ) • 1
  let T:Op (C×D):=(t:ℂ) • 1
  have base:btensor S T=((s*t:ℝ):ℂ) • (1:Op ((A×C)×(B×D))):=by
    change btensor ((s:ℂ) • (1:Op (A×B))) ((t:ℂ) • (1:Op (C×D)))=_
    rw[btensor_smul_left,btensor_smul_right,btensor_one,smul_smul,←Complex.ofReal_mul]
  have hm:=psd_smul_real ((btensor_psd hX.2 hY.1).add (btensor_psd hX.1 hY.2)) (by norm_num : (0:ℝ)≤1/2)
  have hp:=psd_smul_real ((btensor_psd hX.2 hY.2).add (btensor_psd hX.1 hY.1)) (by norm_num : (0:ℝ)≤1/2)
  change (((1/2:ℝ):ℂ) • (btensor (S+X) (T-Y)+btensor (S-X) (T+Y))).PosSemidef at hm
  change (((1/2:ℝ):ℂ) • (btensor (S+X) (T+Y)+btensor (S-X) (T-Y))).PosSemidef at hp
  constructor
  · convert hm using 1
    ext i j
    rw[←base]
    simp only[btensor_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one]
    field_simp <;> norm_num <;> ring
  · convert hp using 1
    ext i j
    rw[←base]
    simp only[btensor_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one]
    field_simp <;> norm_num <;> ring

theorem effect_scaled{X:Op I}(hx:effect X){f:ℝ}(hf:0≤f)(hf1:f≤1):effect ((f:ℂ) • X):=by
  refine ⟨psd_smul_real hx.1 hf,?_⟩
  have h:= (psd_smul_real hx.2 hf).add (psd_smul_real (Matrix.PosSemidef.one (n:=I) (R:=ℂ)) (by linarith : 0≤1-f))
  convert h using 1
  ext i j
  simp[Complex.ofReal_sub,mul_sub,sub_mul] <;> ring

theorem bounded_scaled{X:Op I}{t f:ℝ}(hx:bounded X t)(hf:0≤f):bounded ((f:ℂ) • X) (f*t):=by
  constructor
  · simpa only [Complex.ofReal_mul,smul_sub,smul_smul] using psd_smul_real hx.1 hf
  · simpa only [Complex.ofReal_mul,smul_add,smul_smul] using psd_smul_real hx.2 hf

theorem bounded_mono{X:Op I}{s t:ℝ}(hx:bounded X s)(h:s≤t):bounded X t:=by
  have h0:=psd_smul_real (Matrix.PosSemidef.one (n:=I) (R:=ℂ)) (sub_nonneg.mpr h)
  constructor
  · convert h0.add hx.1 using 1
    ext i j;simp[Complex.ofReal_sub,sub_mul] <;> ring
  · convert h0.add hx.2 using 1
    ext i j;simp[Complex.ofReal_sub,sub_mul] <;> ring

#print axioms bounded_btensor
#print axioms effect_btensor
end
end PlatypusPPT
