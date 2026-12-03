module
public import GeneralChannel
public import PlatypusSend
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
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
variable {m:ℕ}{I J R A B C D H:Type}
variable [Fintype I][DecidableEq I][Fintype J][DecidableEq J]
variable [Fintype R][DecidableEq R][Fintype A][DecidableEq A]
variable [Fintype B][DecidableEq B][Fintype C][DecidableEq C][Fintype D][DecidableEq D]
variable [Fintype H][DecidableEq H]

def gSend (L:QMap (Label m) (Label m)) (X:Op ((R×Label m)×B)):Op (R×(Label m×B)):=
  relabel (sendOut m) (amp L (relabel (sendIn m) X))

theorem gSend_psd{L:QMap (Label m) (Label m)}(hL:CP L){X:Op ((R×Label m)×B)}
    (hX:X.PosSemidef):(gSend L X).PosSemidef:=
  relabel_psd _ (hL.amp_psd (relabel_psd _ hX))

theorem gSend_trace{L:QMap (Label m) (Label m)}(hL:TP L) (X:Op ((R×Label m)×B)):
    (gSend L X).trace=X.trace:=by unfold gSend;rw[relabel_trace,hL.amp,relabel_trace]

theorem gSend_density{L:QMap (Label m) (Label m)}(hL:CP L) (ht:TP L){X:Op ((R×Label m)×B)}
    (hX:density X):density (gSend L X):=⟨gSend_psd hL hX.1,(gSend_trace ht X).trans hX.2⟩

theorem gSend_pt (L:QMap (Label m) (Label m)) (X:Op ((R×Label m)×B)):
    pt (gSend L X)=relabel (sendOut m) (amp (transQ.comp L) (relabel (sendIn m) (pt X))):=by
  ext ⟨r,i,b⟩ ⟨s,j,c⟩
  change L (block (relabel (sendIn m) X) (r,c) (s,b)) j i=
    L (block (relabel (sendIn m) (pt X)) (r,b) (s,c)) j i
  congr 2

theorem amp_addMap (L M:QMap I J) (X:Op (R×I)):amp (L+M) X=amp L X+amp M X:=by
  ext ⟨r,a⟩ ⟨s,b⟩;rfl

theorem amp_split_budget{L M:QMap I J}(hL:CP L) (hM:CP M) (ht:TP (L+M)){X:Op (R×I)}{t:ℝ}
    (hX:budget X t):budget (amp (L-M) X) t:=by
  obtain ⟨P,Q,hP,hQ,rfl,hb⟩:=hX
  rw[amp_subMap,map_sub,map_sub]
  let ap:=amp (R:=R) L
  let am:=amp (R:=R) M
  refine ⟨ap P+am Q,ap Q+am P,(hL.amp_psd hP).add (hM.amp_psd hQ),
    (hL.amp_psd hQ).add (hM.amp_psd hP),?_,?_⟩
  · change (ap P-ap Q)-(am P-am Q)=ap P+am Q-(ap Q+am P);abel
  · have h (Y:Op (R×I)):trR (ap Y)+trR (am Y)=trR Y:=by
      rw[←trR_add];change trR (amp L Y+amp M Y)=_
      rw[←amp_addMap];unfold trR;rw[ht.amp]
    rw[trR_add,trR_add]
    linarith[h P,h Q]

theorem gSend_split_budget (a b:Coeff m) (c:SplitCert a b){X:Op ((R×Label m)×B)}{t:ℝ}
    (hX:budget (pt X) t):budget (pt (gSend (wc a b) X)) t:=by
  rw[gSend_pt,wc_transpose_split a b c]
  exact relabel_budget _ (amp_split_budget (splitPlus_CP _ _ _ _) (splitMinus_CP _ _)
    (split_sum_TP _ _ c) (relabel_budget _ hX))


#print axioms gSend_split_budget

end
end General
end PlatypusPPT
