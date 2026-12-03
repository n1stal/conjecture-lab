module
public import ProfileWitness
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Kronecker
namespace PlatypusPPT
namespace General
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m:ℕ}{A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

abbrev Fresh (A B:Type) (m:ℕ):Type:=((Label m×A)×Label m)×B
def freshOld (p:Fresh A B m):A×B:=(p.1.1.2,p.2)
def freshNew (p:Fresh A B m):Bip m:=(p.1.1.1,p.1.2)

/-- Append a normalized two-register state completely locally at Alice.
The second new factor is the next transmitted physical input. -/
def freshMap (Y:Op (Bip m)):QMap (A×B) (Fresh A B m) where
  toFun X:=fun p q=>Y (freshNew p) (freshNew q)*X (freshOld p) (freshOld q)
  map_add' X Z:=by
    ext p q
    change Y (freshNew p) (freshNew q)*(X+Z) (freshOld p) (freshOld q)=
      Y (freshNew p) (freshNew q)*X (freshOld p) (freshOld q)+Y (freshNew p) (freshNew q)*Z (freshOld p) (freshOld q)
    simp[Matrix.add_apply,mul_add]
  map_smul' c X:=by
    ext p q
    change Y (freshNew p) (freshNew q)*(c*X (freshOld p) (freshOld q))=c*(Y (freshNew p) (freshNew q)*X (freshOld p) (freshOld q))
    ring

theorem freshMap_CP{Y:Op (Bip m)}(hY:Y.PosSemidef):CP (freshMap (A:=A) (B:=B) Y):=by
  let v:(A×B)×(A×B)→ℂ:=fun p=>if p.1=p.2 then 1 else 0
  let e:(A×B)×Fresh A B m→((A×B)×(A×B))×Bip m:=fun p=>((p.1,freshOld p.2),freshNew p.2)
  have he:choi (freshMap (A:=A) (B:=B) Y)=
      (ketProj v ⊗ₖ Y).submatrix e e:=by
    ext ⟨a,p⟩ ⟨b,q⟩
    change Y (freshNew p) (freshNew q)*matrixUnit a b (freshOld p) (freshOld q)=_
    simp[matrixUnit_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,ketProj,Matrix.vecMulVec_apply,
      v,e,Complex.star_def,eq_comm,mul_ite,ite_mul]
    split_ifs <;> simp_all
  unfold CP;rw[he]
  exact ((ketProj_psd v).kronecker hY).submatrix e

theorem freshMap_TP{Y:Op (Bip m)}(hY:density Y):TP (freshMap (A:=A) (B:=B) Y):=by
  let e:Fresh A B m≃Bip m×(A×B):={
    toFun p:=(freshNew p,freshOld p)
    invFun p:=(((p.1.1,p.2.1),p.1.2),p.2.2)
    left_inv:=by rintro ⟨⟨⟨i,a⟩,j⟩,b⟩;rfl
    right_inv:=by rintro ⟨⟨i,j⟩,a,b⟩;rfl}
  intro X
  have he:freshMap Y X=(Y ⊗ₖ X).submatrix e e:=rfl
  rw[he,show (Y ⊗ₖ X).submatrix e e=relabel e (Y ⊗ₖ X) by rfl,relabel_trace,Matrix.trace_kronecker,hY.2,one_mul]

theorem freshMap_ptConj (Y:Op (Bip m)):
    ptConj (freshMap (A:=A) (B:=B) Y)=freshMap Y:=by
  apply LinearMap.ext
  intro X
  ext ⟨⟨⟨i,a⟩,j⟩,b⟩ ⟨⟨⟨i',a'⟩,j'⟩,b'⟩
  rfl

theorem freshMap_PPT{Y:Op (Bip m)}(hY:density Y):
    PPTMap (freshMap (A:=A) (B:=B) Y):=by
  refine ⟨freshMap_CP hY.1,freshMap_TP hY,?_⟩
  rw[freshMap_ptConj];exact freshMap_CP hY.1

/-- Algebraic local append and real channel transmission exactly
produce one new independent copy. Arbitrary old quantum memory remains
untouched; this is an explicit finite protocol, not a reachability axiom. -/
theorem send_freshMap (L:QMap (Label m) (Label m)) (Y:Op (Bip m)) (X:Op (A×B)):
    gSend L (freshMap Y X)=btensor (amp L Y) X:=by
  ext ⟨⟨i,a⟩,j,b⟩ ⟨⟨i',a'⟩,j',b'⟩
  change L (block (relabel (sendIn m) (freshMap Y X)) ((i,a),b) ((i',a'),b')) j j'=
      L (block Y i i') j j'*X (a,b) (a',b')
  have h:block (relabel (sendIn m) (freshMap Y X)) ((i,a),b) ((i',a'),b')=
      X (a,b) (a',b') • block Y i i':=by
    ext u v
    change Y (i,u) (i',v)*X (a,b) (a',b')=X (a,b) (a',b')*Y (i,u) (i',v)
    ring
  rw[h,map_smul]
  simp[Matrix.smul_apply,smul_eq_mul,mul_comm]

def iidProtocol (q:Coeff m) (a:ℝ) (b:Coeff m)
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1):
    (N:ℕ)→Protocol m (powWire (labWire m) N) (powWire (labWire m) N) N
  | 0 => by
    change Protocol m oneWire oneWire 0
    exact .init (1:Op (PUnit×PUnit)) ⟨Matrix.PosSemidef.one,by simp⟩ (by rw[pt_one];exact Matrix.PosSemidef.one)
  | N+1 => by
    change Protocol m (Wire.prod (labWire m) (powWire (labWire m) N))
      (Wire.prod (labWire m) (powWire (labWire m) N)) (N+1)
    let A:=powWire (labWire m) N
    let B:=powWire (labWire m) N
    have hprep:Protocol m (Wire.prod (Wire.prod (labWire m) A) (labWire m)) B N:=
      .step (iidProtocol q a b ha hb hs N) (freshMap (ketProj (profileInput a b)))
        (freshMap_PPT (profileInput_density ha hb hs))
    exact .send hprep

theorem iidProtocol_run{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (N:ℕ):
    run (actual q) (iidProtocol q a b ha hb hs N)=powBip (pairState q a b) N:=by
  induction N with
  | zero=>rfl
  | succ N ih=>
    change gSend (actual q) (freshMap (ketProj (profileInput a b))
      (run (actual q) (iidProtocol q a b ha hb hs N)))=btensor (pairState q a b) (powBip (pairState q a b) N)
    rw[ih,send_freshMap,physical_pair_output hq ha]


#print axioms freshMap_PPT
#print axioms send_freshMap
#print axioms iidProtocol_run

end
end General
end PlatypusPPT
