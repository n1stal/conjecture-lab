module
public import GeneralSendCore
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

/-- Group an arbitrary local counter pair with the physical bipartite wires. -/
abbrev WithCnt (A B H:Type):Type:=(A×H)×(B×H)
def groupCnt : WithCnt A B H ≃ (H×H)×(A×B) where
  toFun p:=((p.1.2,p.2.2),(p.1.1,p.2.1))
  invFun p:=((p.2.1,p.1.1),(p.2.2,p.1.2))
  left_inv:=by rintro ⟨⟨a,k⟩,b,l⟩;rfl
  right_inv:=by rintro ⟨⟨k,l⟩,a,b⟩;rfl

def cntBlock (X:Op (WithCnt A B H)) (s t:H×H):Op (A×B):=
  fun p q=>X ((p.1,s.1),(p.2,s.2)) ((q.1,t.1),(q.2,t.2))
def cntAmp (L:QMap (A×B) (C×D)) (X:Op (WithCnt A B H)):Op (WithCnt C D H):=
  relabel groupCnt (amp L (relabel (groupCnt : WithCnt A B H ≃ _).symm X))
@[simp] theorem cntAmp_entry (L:QMap (A×B) (C×D)) (X:Op (WithCnt A B H))
    (s t:H×H) (p q:C×D):
    cntBlock (cntAmp L X) s t p q=L (cntBlock X s t) p q:=rfl

theorem cntAmp_psd{L:QMap (A×B) (C×D)}(hL:CP L){X:Op (WithCnt A B H)}(hX:X.PosSemidef):
    (cntAmp L X).PosSemidef:=relabel_psd _ (hL.amp_psd (relabel_psd _ hX))
theorem cntAmp_trace{L:QMap (A×B) (C×D)}(hL:TP L) (X:Op (WithCnt A B H)):
    (cntAmp L X).trace=X.trace:=by unfold cntAmp;rw[relabel_trace,hL.amp,relabel_trace]
theorem cntAmp_density{L:QMap (A×B) (C×D)}(hL:CP L) (ht:TP L){X:Op (WithCnt A B H)}(hX:density X):
    density (cntAmp L X):=⟨cntAmp_psd hL hX.1,(cntAmp_trace ht X).trans hX.2⟩

theorem cntAmp_pt (L:QMap (A×B) (C×D)) (X:Op (WithCnt A B H)):
    pt (cntAmp L X)=cntAmp (ptConj L) (pt X):=by
  ext ⟨⟨a,k⟩,b,l⟩ ⟨⟨c,k'⟩,d,l'⟩
  rfl

theorem cntAmp_budget{L:QMap (A×B) (C×D)}(hL:PPTMap L){X:Op (WithCnt A B H)}{t:ℝ}
    (hX:budget (pt X) t):budget (pt (cntAmp L X)) t:=by
  rw[cntAmp_pt]
  obtain ⟨P,Q,hP,hQ,he,hb⟩:=hX
  rw[he]
  let T:=ptConj L
  have htp:TP T:=by intro Y;simp only[T,ptConj_apply,trace_pt];rw[hL.2.1,trace_pt]
  refine ⟨cntAmp T P,cntAmp T Q,cntAmp_psd hL.2.2 hP,cntAmp_psd hL.2.2 hQ,?_,?_⟩
  · unfold cntAmp;rw[relabel_sub,map_sub,relabel_sub]
  · simpa only[trR,cntAmp_trace htp] using hb

/-- Unnormalized contraction against the all-ones vector on both local
counter registers; every matrix entry is a finite sum. -/
def sumCnt (X:Op (WithCnt A B H)):Op (A×B):=∑s:H×H,∑t:H×H,cntBlock X s t
def getCnt (X:Op (WithCnt A B H)) (t:H×H):Op (A×B):=cntBlock X t t

theorem sumCnt_cntAmp (L:QMap (A×B) (C×D)) (X:Op (WithCnt A B H)):
    sumCnt (cntAmp L X)=L (sumCnt X):=by
  unfold sumCnt
  rw[map_sum]
  apply sum_congr rfl
  intro s _
  rw[map_sum]
  apply sum_congr rfl
  intro t _
  ext p q
  exact cntAmp_entry L X s t p q


#print axioms cntAmp_budget
#print axioms sumCnt_cntAmp

end
end General
end PlatypusPPT
