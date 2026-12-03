module
public import ProtocolData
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

variable {A B I J U V R:Type}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable [Fintype R] [DecidableEq R]

/-- Local ampliation in arbitrary chosen tensor order. -/
def eqAmp (e:U≃R×I) (f:V≃R×J) (L:QMap I J):QMap U V where
  toFun X:=relabel f (amp L (relabel e.symm X))
  map_add' X Y:=by ext p q;simp[relabel,Matrix.submatrix_add,map_add]
  map_smul' c X:=by ext p q;simp[relabel,Matrix.submatrix_smul,map_smul]

theorem eqAmp_entry (e:U≃R×I) (f:V≃R×J) (L:QMap I J) (X:Op U) (p q:V):
    eqAmp e f L X p q=
      L (fun i j=>X (e.symm ((f p).1,i)) (e.symm ((f q).1,j))) (f p).2 (f q).2:=rfl

theorem eqAmp_CP (e:U≃R×I) (f:V≃R×J) {L:QMap I J} (hL:CP L):
    CP (eqAmp e f L):=by
  let v:R×R→ℂ:=fun p=>if p.1=p.2 then 1 else 0
  let g:(U×V)→((R×R)×(I×J)):=fun p=>(((e p.1).1,(f p.2).1),((e p.1).2,(f p.2).2))
  have he:choi (eqAmp e f L)=(ketProj v ⊗ₖ choi L).submatrix g g:=by
    ext ⟨i,p⟩ ⟨j,q⟩
    rw[choi_apply,eqAmp_entry]
    have hb:(fun x y=>matrixUnit i j (e.symm ((f p).1,x)) (e.symm ((f q).1,y)))=
      ((if (e i).1=(f p).1∧(e j).1=(f q).1 then 1 else 0):ℂ) • matrixUnit (e i).2 (e j).2:=by
      ext x y
      simp only[matrixUnit_apply,Matrix.smul_apply,smul_eq_mul]
      have ei (x:I):e.symm ((f p).1,x)=i↔(f p).1=(e i).1∧x=(e i).2:=by
        rw[←e.apply_eq_iff_eq,Equiv.apply_symm_apply]
        exact Prod.ext_iff
      have ej (y:I):e.symm ((f q).1,y)=j↔(f q).1=(e j).1∧y=(e j).2:=by
        rw[←e.apply_eq_iff_eq,Equiv.apply_symm_apply]
        exact Prod.ext_iff
      simp only[ei,ej]
      by_cases h1:(e i).1=(f p).1 <;> by_cases h2:(e j).1=(f q).1 <;> simp[h1,h2,eq_comm]
    rw[hb,map_smul]
    simp[Matrix.smul_apply,Matrix.kronecker_apply,Matrix.submatrix_apply,g,v,ketProj,Matrix.vecMulVec_apply,
      Complex.star_def,choi_apply]
    split_ifs <;> simp_all
  unfold CP
  rw[he]
  exact ((ketProj_psd v).kronecker hL).submatrix g

theorem eqAmp_TP (e:U≃R×I) (f:V≃R×J) {L:QMap I J} (hL:TP L):
    TP (eqAmp e f L):=by
  intro X
  change (relabel f (amp L (relabel e.symm X))).trace=X.trace
  rw[relabel_trace,hL.amp,relabel_trace]

def aliceIndex : ((A×I)×B)≃((A×B)×I) where
  toFun p:=((p.1.1,p.2),p.1.2)
  invFun p:=((p.1.1,p.2),p.1.2)
  left_inv:=by rintro ⟨⟨a,i⟩,b⟩;rfl
  right_inv:=by rintro ⟨⟨a,b⟩,i⟩;rfl

def bobIndex : (A×(I×B))≃((A×B)×I) where
  toFun p:=((p.1,p.2.2),p.2.1)
  invFun p:=(p.1.1,(p.2,p.1.2))
  left_inv:=by rintro ⟨a,i,b⟩;rfl
  right_inv:=by rintro ⟨⟨a,b⟩,i⟩;rfl

def localAlice (L:QMap I J):QMap ((A×I)×B) ((A×J)×B):=eqAmp aliceIndex aliceIndex L
def localBob (L:QMap I J):QMap (A×(I×B)) (A×(J×B)):=eqAmp bobIndex bobIndex L

theorem localAlice_pt (L:QMap I J):
    ptConj (localAlice (A:=A) (B:=B) L)=localAlice L:=by
  apply LinearMap.ext
  intro X
  ext ⟨⟨a,i⟩,b⟩ ⟨⟨a',j⟩,b'⟩
  rfl

theorem localBob_pt (L:QMap I J):
    ptConj (localBob (A:=A) (B:=B) L)=localBob (transQ.comp (L.comp transQ)):=by
  apply LinearMap.ext
  intro X
  ext ⟨a,i,b⟩ ⟨a',j,b'⟩
  rfl

theorem transposeConj_CP {L:QMap I J} (hL:CP L):CP (transQ.comp (L.comp transQ)):=by
  have he:choi (transQ.comp (L.comp transQ))=(choi L)ᵀ:=by
    ext ⟨i,p⟩ ⟨j,q⟩
    have h:(matrixUnit i j)ᵀ=matrixUnit j i:=by ext a b;simp[matrixUnit_apply,Matrix.transpose_apply,and_comm]
    change L ((matrixUnit i j)ᵀ) q p=L (matrixUnit j i) q p
    rw[h]
  unfold CP;rw[he];exact hL.transpose

theorem localAlice_PPT {L:QMap I J} (hL:CP L) (hT:TP L):
    PPTMap (localAlice (A:=A) (B:=B) L):=by
  refine ⟨eqAmp_CP _ _ hL,eqAmp_TP _ _ hT,?_⟩
  rw[localAlice_pt];exact eqAmp_CP _ _ hL

theorem localBob_PPT {L:QMap I J} (hL:CP L) (hT:TP L):
    PPTMap (localBob (A:=A) (B:=B) L):=by
  refine ⟨eqAmp_CP _ _ hL,eqAmp_TP _ _ hT,?_⟩
  rw[localBob_pt];exact eqAmp_CP _ _ (transposeConj_CP hL)

variable {m d:ℕ}

/-- If a physical channel factorizes as local pre-processing, another
physical channel, and local post-processing, every interleaved quantum
operator equality survives with arbitrary Alice/Bob spectator memories. -/
theorem send_factor (C:QMap (Label m) (Label d)) (E:QMap (Label d) (Label m))
    (S:QMap (Label d) (Label d)) (X:Op ((A×Label m)×B)):
    gSend (E.comp (S.comp C)) X=localBob E (gSend S (localAlice C X)):=by
  ext ⟨a,i,b⟩ ⟨a',j,b'⟩
  rfl

/-- Explicit same-use adaptive simulation, not a nonphysical conversion
between numerical capacity bounds. -/
def simulateProtocol (C:QMap (Label m) (Label d)) (E:QMap (Label d) (Label m))
    (hC:CP C) (htC:TP C) (hE:CP E) (htE:TP E)
    {A B:Wire} {N:ℕ} (p:Protocol m A B N):Protocol d A B N:=
  match p with
  | .init X hd hp => .init X hd hp
  | .step p L hp => .step (simulateProtocol C E hC htC hE htE p) L hp
  | .rewire p e f => .rewire (simulateProtocol C E hC htC hE htE p) e f
  | .send p =>
    .step (.send (.step (simulateProtocol C E hC htC hE htE p)
      (localAlice C) (localAlice_PPT hC htC))) (localBob E) (localBob_PPT hE htE)

theorem simulateProtocol_run
    (C:QMap (Label m) (Label d)) (E:QMap (Label d) (Label m))
    (hC:CP C) (htC:TP C) (hE:CP E) (htE:TP E)
    (S:QMap (Label d) (Label d))
    {A B:Wire} {N:ℕ} (p:Protocol m A B N):
    run S (simulateProtocol C E hC htC hE htE p)=run (E.comp (S.comp C)) p:=by
  induction p with
  | init X hd hp=>rfl
  | step p L hL ih=>
    change L (run S (simulateProtocol C E hC htC hE htE p))=L (run (E.comp (S.comp C)) p)
    rw[ih]
  | rewire p e f ih=>
    change relabel (e.prodCongr f) (run S (simulateProtocol C E hC htC hE htE p))=_
    rw[ih];rfl
  | send p ih=>
    change localBob E (gSend S (localAlice C (run S (simulateProtocol C E hC htC hE htE p))))=
      gSend (E.comp (S.comp C)) (run (E.comp (S.comp C)) p)
    rw[ih,send_factor]

#print axioms eqAmp_CP
#print axioms localAlice_PPT
#print axioms localBob_PPT
#print axioms simulateProtocol_run
end
end General
end PlatypusPPT
