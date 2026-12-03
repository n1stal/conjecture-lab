module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators Kronecker ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

abbrev Op (I:Type): Type := Matrix I I ℂ
section
variable {I J A B C D : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def ketProj (v:I→ℂ):Op I:=Matrix.vecMulVec v (star v)
def trR (X:Op I):ℝ:=X.trace.re
def pairing (X Y:Op I):ℝ:=(X*Y).trace.re
def density (X:Op I):Prop:=X.PosSemidef ∧ X.trace=1

def pt (X:Op (A×B)):Op (A×B):=fun i j=>X (i.1,j.2) (j.1,i.2)
@[simp] theorem pt_add (X Y:Op (A×B)):pt (X+Y)=pt X+pt Y:=rfl
@[simp] theorem pt_smul (a:ℂ)(X:Op (A×B)):pt (a • X)=a • pt X:=rfl

end

section
variable {I J K R A B C D : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

abbrev QMap (I J:Type):Type:=Op I →ₗ[ℂ] Op J

def matrixUnit (i j:I):Op I:=Matrix.single i j 1
def block (X:Op (R×I))(r s:R):Op I:=fun i j=>X (r,i) (s,j)
def amp (L:QMap I J):QMap (R×I) (R×J) where
  toFun X:=fun p q=>L (block X p.1 q.1) p.2 q.2
  map_add' X Y:=by
    ext ⟨r,a⟩ ⟨s,b⟩
    change L (block X r s+block Y r s) a b=(L (block X r s)+L (block Y r s)) a b
    rw[map_add]
  map_smul' t X:=by
    ext ⟨r,a⟩ ⟨s,b⟩
    change L (t • block X r s) a b=(t • L (block X r s)) a b
    rw[map_smul]
def choi (L:QMap I J):Op (I×J):=fun p q=>L (matrixUnit p.1 q.1) p.2 q.2
def CP (L:QMap I J):Prop:=(choi L).PosSemidef
def TP (L:QMap I J):Prop:=∀X:Op I,(L X).trace=X.trace
def ptMap : QMap (A×B) (A×B) where
  toFun:=pt
  map_add':=pt_add
  map_smul':=pt_smul
def ptConj (L:QMap (A×B) (C×D)):QMap (A×B) (C×D):=ptMap.comp (L.comp ptMap)
def PPTMap (L:QMap (A×B) (C×D)):Prop:=CP L ∧ TP L ∧ CP (ptConj L)
end

section
variable {I J R:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J][Fintype R][DecidableEq R]
def adMap (K:Matrix J I ℂ):QMap I J where
  toFun X:=K*X*Kᴴ
  map_add' X Y:=by rw[Matrix.mul_add,Matrix.add_mul]
  map_smul' t X:=by simp[Matrix.mul_smul,Matrix.smul_mul]
abbrev Label(m:ℕ):Type:=Option (Fin m)
end

section
variable {I J R A B C D:Type}
variable [Fintype I][DecidableEq I][Fintype J][DecidableEq J]
variable [Fintype R][DecidableEq R][Fintype A][DecidableEq A]
variable [Fintype B][DecidableEq B][Fintype C][DecidableEq C][Fintype D][DecidableEq D]
def relabel(e:I≃J)(X:Op J):Op I:=X.submatrix e e
def sendIn(m:ℕ):((R×B)×Label m)≃((R×Label m)×B) where
  toFun p:=((p.1.1,p.2),p.1.2)
  invFun p:=((p.1.1,p.2),p.1.2)
  left_inv:=by rintro ⟨⟨r,b⟩,i⟩;rfl
  right_inv:=by rintro ⟨⟨r,i⟩,b⟩;rfl

def sendOut(m:ℕ):(R×(Label m×B))≃((R×B)×Label m) where
  toFun p:=((p.1,p.2.2),p.2.1)
  invFun p:=(p.1.1,(p.2,p.1.2))
  left_inv:=by rintro ⟨r,i,b⟩;rfl
  right_inv:=by rintro ⟨⟨r,b⟩,i⟩;rfl
end

section
variable {A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
abbrev Target(K:ℕ):Type:=Fin K×Fin K
def eqKet(K:ℕ):Target K→ℂ:=fun p=>if p.1=p.2 then 1 else 0
def phi(K:ℕ):Op (Target K):=(1/(K:ℂ)) • ketProj (eqKet K)
end

structure Wire where
  T : Type
  ft : Fintype T
  de : DecidableEq T

attribute [instance] Wire.ft Wire.de

abbrev Wire.mkType(T:Type)[Fintype T][DecidableEq T]:Wire:=⟨T,inferInstance,inferInstance⟩
abbrev Wire.prod(A B:Wire):Wire:=Wire.mkType (A.T×B.T)
abbrev oneWire:Wire:=Wire.mkType PUnit
abbrev labWire(m:ℕ):Wire:=Wire.mkType (Label m)
abbrev finWire(K:ℕ):Wire:=Wire.mkType (Fin K)

namespace General
section
variable {m:ℕ}
abbrev Coeff (m:ℕ):Type:=Fin m→ℝ
def kraus (a b:Coeff m) (i:Fin m):Op (Label m):=
  (a i:ℂ) • matrixUnit (some i) none+(b i:ℂ) • matrixUnit none (some i)
def wc (a b:Coeff m):QMap (Label m) (Label m):=∑i:Fin m,adMap (kraus a b i)
def probability (q:Coeff m):Prop:=(∀i,0≤q i) ∧ ∑i,q i=1
def flagAmplitude (q:Coeff m):Coeff m:=fun i=>Real.sqrt (q i)
def labelAmplitude (m:ℕ):Coeff m:=fun _=>1
def actual (q:Coeff m):QMap (Label m) (Label m):=wc (flagAmplitude q) (labelAmplitude m)
end

section
variable {m:ℕ}{I J R A B C D H:Type}
variable [Fintype I][DecidableEq I][Fintype J][DecidableEq J]
variable [Fintype R][DecidableEq R][Fintype A][DecidableEq A]
variable [Fintype B][DecidableEq B][Fintype C][DecidableEq C][Fintype D][DecidableEq D]
variable [Fintype H][DecidableEq H]
def gSend (L:QMap (Label m) (Label m)) (X:Op ((R×Label m)×B)):Op (R×(Label m×B)):=
  relabel (sendOut m) (amp L (relabel (sendIn m) X))
end

section
inductive Protocol (m:ℕ) : (A B:Wire)→ℕ→Type 1
  | init {A B:Wire}(X:Op (A.T×B.T)) (hd:density X) (hp:(pt X).PosSemidef):Protocol m A B 0
  | step {A B C D:Wire}{r:ℕ}(p:Protocol m A B r) (L:QMap (A.T×B.T) (C.T×D.T)) (hp:PPTMap L):Protocol m C D r
  | send {A B:Wire}{r:ℕ}(p:Protocol m (Wire.prod A (labWire m)) B r):
      Protocol m A (Wire.prod (labWire m) B) (r+1)
  | rewire {A B C D:Wire}{r:ℕ}(p:Protocol m A B r) (e:C.T≃A.T) (f:D.T≃B.T):Protocol m C D r

variable {m N r:ℕ}{A B:Wire}

def run (L:QMap (Label m) (Label m)){A B:Wire}{r:ℕ}(p:Protocol m A B r):Op (A.T×B.T):=
  match p with
  | .init X _ _ => X
  | .step p L' _ => L' (run L p)
  | .send p => gSend L (run L p)
  | .rewire p e f => relabel (e.prodCongr f) (run L p)
end

section
variable {m:ℕ}
def excess (q:Coeff m) (l:ℝ):ℝ:=∑i:Fin m,max 0 (q i-l)
def rightRate (q:Coeff m) (l:ℝ):ℝ:=∑i:Fin m,q i*Real.log (q i/min (q i) l)
structure RateRoot (q:Coeff m) where
  lam:ℝ
  lam_pos:0<lam
  excess_pos:0<excess q lam
  equal_rate:Real.log (1+lam/excess q lam)=rightRate q lam

namespace RateRoot
variable {q:Coeff m}(c:RateRoot q)
def T:ℝ:=excess q c.lam
def x:ℝ:=c.lam/c.T
def rate:ℝ:=Real.log (1+c.x)
end RateRoot
end

section
variable {m:ℕ}{q:Coeff m}
def AchievableRate (q:Coeff m) (R:ℝ):Prop:=
    ∀ε:ℝ,0<ε→∃N0:ℕ,∀N≥N0,∃K:ℕ,0<K∧
      Real.exp ((N:ℝ)*(R-ε))≤(K:ℝ)∧
      ∃p:Protocol m (finWire K) (finWire K) N,
        1-ε≤pairing (phi K) (run (actual q) p)
end

variable {m:ℕ}

/-- Exact assisted capacity of the physical general platypus channel,
including profiles with zero entries, together with uniqueness of the
water-filling root and a uniform strong converse. No unassisted claim. -/
theorem palomar_main_result (q:Coeff m) (hq:probability q):
    ∃c:RateRoot q,(∀d:RateRoot q,d.lam=c.lam)∧
      (∀R:ℝ,AchievableRate q R↔R≤c.rate)∧
      ∀η:ℝ,0<η→∃bound:ℕ→ℝ,Tendsto bound atTop (𝓝 0)∧
        ∀(N K:ℕ),0<K→∀p:Protocol m (finWire K) (finWire K) N,
          Real.exp ((N:ℝ)*(c.rate+η))≤(K:ℝ)→
          pairing (phi K) (run (actual q) p)≤bound N:=by
  sorry

end General
end
end PlatypusPPT
