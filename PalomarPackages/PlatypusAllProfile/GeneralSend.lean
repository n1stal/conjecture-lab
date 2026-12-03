module
public import CounterAmp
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

def embedCnt (t:H×H):A×B→WithCnt A B H:=fun p=>((p.1,t.1),(p.2,t.2))

theorem getCnt_psd{X:Op (WithCnt A B H)}(hX:X.PosSemidef) (t:H×H):(getCnt X t).PosSemidef:=hX.submatrix (embedCnt t)

theorem trace_getCnt_sum (X:Op (WithCnt A B H)):
    ∑t:H×H,(getCnt X t).trace=X.trace:=by
  change (∑t:H×H,∑p:A×B,X (embedCnt t p) (embedCnt t p))=∑p:WithCnt A B H,X p p
  calc
    _=∑p:(H×H)×(A×B),X (groupCnt.symm p) (groupCnt.symm p):=by
      exact (Fintype.sum_prod_type (fun p:(H×H)×(A×B)=>X (groupCnt.symm p) (groupCnt.symm p))).symm
    _=_:=Fintype.sum_equiv groupCnt.symm _ _ (fun _=>rfl)

theorem trace_getCntReal_sum (X:Op (WithCnt A B H)):
    ∑t:H×H,trR (getCnt X t)=trR X:=by
  unfold trR
  rw[←Complex.re_sum,trace_getCnt_sum]

theorem trR_getCnt_le{X:Op (WithCnt A B H)}(hX:X.PosSemidef) (t:H×H):
    trR (getCnt X t)≤trR X:=by
  rw[←trace_getCntReal_sum]
  exact Finset.single_le_sum (fun s _=>psd_traceReal (getCnt_psd hX s)) (Finset.mem_univ t)

theorem pt_getCnt (X:Op (WithCnt A B H)) (t:H×H):pt (getCnt X t)=getCnt (pt X) t:=rfl
theorem getCnt_budget{X:Op (WithCnt A B H)}{c:ℝ}(h:budget X c) (t:H×H):budget (getCnt X t) c:=by
  obtain ⟨P,Q,hP,hQ,rfl,hb⟩:=h
  refine ⟨getCnt P t,getCnt Q t,getCnt_psd hP t,getCnt_psd hQ t,rfl,?_⟩
  exact (add_le_add (trR_getCnt_le hP t) (trR_getCnt_le hQ t)).trans hb

theorem cntEmbed_contract (X:Op (WithCnt A B H)) (s t:H×H):
    (basisEmbed (embedCnt s))ᴴ*X*basisEmbed (embedCnt t)=cntBlock X s t:=
  basisEmbed_contraction _ _ _

/-- Pinching inequality after summing all coherent count entries. A direct
positive Gram expansion avoids an appeal to a probabilistic history. -/
theorem sumCnt_pinching{X:Op (WithCnt A B H)}(hX:X.PosSemidef):
    (((Fintype.card (H×H):ℂ) • ∑t:H×H,getCnt X t)-sumCnt X).PosSemidef:=by
  let E:H×H→Matrix (WithCnt A B H) (A×B) ℂ:=fun t=>basisEmbed (embedCnt t)
  have he (s t:H×H):(E s)ᴴ*X*E t=cntBlock X s t:=cntEmbed_contract X s t
  have h:(∑s:H×H,∑t:H×H,(E s-E t)ᴴ*X*(E s-E t)).PosSemidef:=by
    apply Matrix.posSemidef_sum
    intro s _
    apply Matrix.posSemidef_sum
    intro t _
    exact hX.conjTranspose_mul_mul_same _
  have h':((1/2:ℂ) • ∑s:H×H,∑t:H×H,(E s-E t)ᴴ*X*(E s-E t)).PosSemidef:=
    h.smul (by norm_num[Complex.nonneg_iff])
  convert h' using 1
  simp only[Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,he]
  unfold sumCnt getCnt
  ext p q
  simp only[Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Matrix.sum_apply]
  have e:(∑s:H×H,∑t:H×H,cntBlock X t s p q)=(∑s:H×H,∑t:H×H,cntBlock X s t p q):=Finset.sum_comm
  simp only[Finset.sum_sub_distrib]
  rw[e]
  simp only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]
  ring

#print axioms getCnt_budget
#print axioms sumCnt_pinching
end
end General
end PlatypusPPT
