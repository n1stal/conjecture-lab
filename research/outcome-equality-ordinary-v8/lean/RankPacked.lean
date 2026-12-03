module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
@[expose] public section
namespace TernaryRank
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
abbrev Packed := Nat × Nat
def empty : Packed := (0,0)
def unit (j:Nat) : Packed := (2^j,0)
def diff (a b:Nat) : Nat := a ^^^ (a &&& b)
def val (p:Packed)(j:Nat) : ZMod 3 :=
  (if p.1.testBit j then 1 else 0)-(if p.2.testBit j then 1 else 0)
def neg (p:Packed) : Packed := (p.2,p.1)
def add (p q:Packed) : Packed :=
 let a:=diff p.1 p.2
 let b:=diff p.2 p.1
 let c:=diff q.1 q.2
 let d:=diff q.2 q.1
 (diff a (c|||d) ||| diff c (a|||b) ||| (b&&&d),
  diff b (c|||d) ||| diff d (a|||b) ||| (a&&&c))
theorem val_empty (j:Nat):val empty j=0:=by simp[val,empty]
theorem val_unit (j k:Nat):val (unit j) k=if j=k then 1 else 0:=by
  simp[val,unit,Nat.testBit_two_pow]
theorem val_neg (p:Packed)(j:Nat):val (neg p) j= - val p j:=by
  unfold val neg; ring
theorem val_add (p q:Packed)(j:Nat):val (add p q) j=val p j+val q j:=by
  simp only [val,add,diff,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  generalize p.1.testBit j=a
  generalize p.2.testBit j=b
  generalize q.1.testBit j=c
  generalize q.2.testBit j=d
  cases a <;>cases b <;>cases c <;>cases d <;>decide
def scale (p:Packed)(i:Nat)(r:Packed):Packed :=
  if p.1.testBit i then if p.2.testBit i then empty else r
  else if p.2.testBit i then neg r else empty
theorem val_scale (p r:Packed)(i j:Nat):val (scale p i r) j=val p i*val r j:=by
  by_cases a:p.1.testBit i=true <;>by_cases b:p.2.testBit i=true <;>
    simp [scale,val,a,b,empty,neg]
def combine {n:Nat}(rows:Fin n→Packed)(c:Packed):Packed :=
  (List.ofFn fun i=>scale c i.val (rows i)).foldr add empty
theorem val_fold (L:List Packed)(j:Nat):val (L.foldr add empty) j=(L.map (fun p=>val p j)).sum:=by
  induction L with
  | nil=>simp[val_empty]
  | cons p L ih=>simp[val_add,ih]
theorem val_combine {n:Nat}(rows:Fin n→Packed)(c:Packed)(j:Nat):
    val (combine rows c) j=∑i:Fin n,val c i.val*val (rows i) j:=by
  rw[combine,val_fold]
  simp only[List.map_ofFn,Function.comp_def,List.sum_ofFn,val_scale]
theorem det_ne {n:Nat}(M:Matrix (Fin n) (Fin n) ℤ)(rows inv:Fin n→Packed)
    (hmatches:∀i j,val (rows i) j.val=(M i j:ZMod 3))
    (check:∀i,combine rows (inv i)=unit i.val):M.det≠0:=by
  let hom:=Int.castRingHom (ZMod 3)
  let P:Matrix (Fin n) (Fin n) (ZMod 3):=fun i j=>val (inv i) j.val
  have hh:P*hom.mapMatrix M=1:=by
    ext i j
    have z:=congrArg (fun r=>val r j.val) (check i)
    rw[val_combine,val_unit] at z
    simp_rw[hmatches] at z
    rw[Matrix.mul_apply,Matrix.one_apply]
    change (∑ x:Fin n,val (inv i) x.val*(M x j:ZMod 3)) = (if i=j then 1 else 0)
    simpa [Fin.ext_iff] using z
  have nz:=Matrix.det_ne_zero_of_left_inverse hh
  intro h
  rw[←hom.map_det,h,map_zero] at nz
  exact nz rfl
theorem real_null {n:Nat}(M:Matrix (Fin n) (Fin n) ℤ)(h:M.det≠0)
    (x:Fin n→ℝ)(hx:∀i,∑j,(M i j:ℝ)*x j=0):∀j,x j=0:=by
  let hom:=Int.castRingHom ℝ
  let N:=hom.mapMatrix M
  have hd:N.det≠0:=by
    change (hom.mapMatrix M).det≠0;rw[←hom.map_det];change (M.det:ℝ)≠0;exact_mod_cast h
  have hi:IsUnit N:=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hz:N.mulVec x = N.mulVec 0:=by
    funext i
    simpa[N,hom,Matrix.mulVec,dotProduct] using hx i
  have eq: x=0:= (Matrix.mulVec_injective_iff_isUnit.mpr hi) hz
  intro j;exact congrFun eq j
#print axioms det_ne
#print axioms real_null
end TernaryRank
