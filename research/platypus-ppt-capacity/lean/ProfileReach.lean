module
public import ProfilePrep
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

/-- Tensor factors indexed by their physical word coordinates. -/
def wordReg (L:Type):(N:ℕ)→(Fin N→L)≃Reg L N
  | 0 => {
      toFun _:=PUnit.unit
      invFun _:=fun i=>Fin.elim0 i
      left_inv:=by intro w;funext i;exact Fin.elim0 i
      right_inv:=by intro u;cases u;rfl}
  | N+1 => (Fin.consEquiv (fun _:Fin (N+1)=>L)).symm.trans
      ((Equiv.refl L).prodCongr (wordReg L N))

abbrev Word (m N:ℕ):Type:=Fin N→Label m
abbrev WordPair (m N:ℕ):Type:=Word m N×Word m N
abbrev wordWire (m N:ℕ):Wire:=Wire.mkType (Word m N)

def sitePair (p:WordPair m N) (i:Fin N):Bip m:=(p.1 i,p.2 i)
def wordTensor (X:Op (Bip m)) (N:ℕ):Op (WordPair m N):=
    fun p q=>∏i:Fin N,X (sitePair p i) (sitePair q i)

@[simp] theorem wordTensor_apply (X:Op (Bip m)) (N:ℕ) (p q:WordPair m N):
    wordTensor X N p q=∏i:Fin N,X (sitePair p i) (sitePair q i):=rfl

theorem wordTensor_relabel (X:Op (Bip m)) (N:ℕ):
    wordTensor X N=relabel ((wordReg (Label m) N).prodCongr (wordReg (Label m) N)) (powBip X N):=by
  induction N with
  | zero=>
    ext p q
    simp[wordTensor,relabel,wordReg,powBip,Matrix.one_apply] <;> rfl
  | succ N ih=>
    ext p q
    rw[wordTensor_apply,Fin.prod_univ_succ]
    change X (p.1 0,p.2 0) (q.1 0,q.2 0)*(wordTensor X N
      ((fun i=>p.1 i.succ),(fun i=>p.2 i.succ)) ((fun i=>q.1 i.succ),(fun i=>q.2 i.succ)))=
        X (p.1 0,p.2 0) (q.1 0,q.2 0)*_
    rw[ih]
    rfl

theorem wordTensor_psd{X:Op (Bip m)}(hX:X.PosSemidef) (N:ℕ):
    (wordTensor X N).PosSemidef:=by
  rw[wordTensor_relabel]
  apply relabel_psd
  induction N with
  | zero=>exact Matrix.PosSemidef.one
  | succ N ih=>exact btensor_psd hX ih

theorem wordTensor_density{X:Op (Bip m)}(hX:density X) (N:ℕ):
    density (wordTensor X N):=by
  refine ⟨wordTensor_psd hX.1 N,?_⟩
  rw[wordTensor_relabel,relabel_trace,(powBip_density hX N).2]

theorem wordTensor_pt (X:Op (Bip m)) (N:ℕ):pt (wordTensor X N)=wordTensor (pt X) N:=by
  ext p q;rfl

theorem wordTensor_bounded{X:Op (Bip m)}{t:ℝ}(hX:bounded X t) (N:ℕ):
    bounded (wordTensor X N) (t^N):=by
  rw[wordTensor_relabel]
  let e:WordPair m N≃Reg (Label m) N×Reg (Label m) N:=(wordReg (Label m) N).prodCongr (wordReg (Label m) N)
  have he:relabel e (((t^N:ℝ):ℂ) • (1:Op (Reg (Label m) N×Reg (Label m) N)))=
      ((t^N:ℝ):ℂ) • (1:Op (WordPair m N)):=by
    ext p q
    change ((t^N:ℝ):ℂ)*(1:Op (Reg (Label m) N×Reg (Label m) N)) (e p) (e q)=
      ((t^N:ℝ):ℂ)*(1:Op (WordPair m N)) p q
    rw[Matrix.one_apply,Matrix.one_apply]
    by_cases h:p=q
    · subst q;simp
    · have h':e p≠e q:=fun he=>h (e.injective he)
      simp[h,h']
  obtain ⟨h1,h2⟩:=powBip_bounded hX N
  constructor
  · have h:=relabel_psd e h1
    rw[relabel_sub,he] at h
    exact h
  · have h:=relabel_psd e h2
    rw[relabel_add,he] at h
    exact h

def wordIidProtocol (q:Coeff m) (a:ℝ) (b:Coeff m)
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (N:ℕ):
    Protocol m (wordWire m N) (wordWire m N) N:=
  .rewire (iidProtocol q a b ha hb hs N) (wordReg (Label m) N) (wordReg (Label m) N)

theorem wordIidProtocol_run{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (N:ℕ):
    run (actual q) (wordIidProtocol q a b ha hb hs N)=wordTensor (pairState q a b) N:=by
  unfold wordIidProtocol
  change relabel ((wordReg (Label m) N).prodCongr (wordReg (Label m) N))
    (run (actual q) (iidProtocol q a b ha hb hs N))=_
  rw[iidProtocol_run hq ha hb hs,wordTensor_relabel]

#print axioms wordTensor_bounded
#print axioms wordIidProtocol_run
end
end General
end PlatypusPPT
