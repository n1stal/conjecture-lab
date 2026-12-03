module
public import OrdinaryExcessStage
public import OrdExAll
@[expose] public section
namespace OrdinaryExcess
open InfiniteEquality
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem base_ordinary_normal:InfiniteEquality.ordinaryNormal (C:=L0) (ExcessSharp.w 0):=
  ordinary_normal_from null_s null_a null_h
/-- For every k=12+n, a raw outcome equality inequality is a facet of both
the projected and ordinary local polytope, has exactly k+3 Alice and k+64
Bob inputs; the maximum is k-1 local and exactly k physically, including
with unrestricted nonsignaling normalized probabilities.  The positive
side is achieved by a normalized four-dimensional state and PVMs. -/
theorem ordinary_excess_three_facets (n:ℕ):
    Fintype.card (Iter L0 n)=12+n ∧
    Fintype.card (Iter A0 n)=15+n ∧ Fintype.card (Iter B0 n)=76+n ∧
    min (Fintype.card (Iter A0 n)) (Fintype.card (Iter B0 n))=Fintype.card (Iter L0 n)+3 ∧
    Module.finrank ℝ (vectorSpan ℝ (localBody (Iter A0 n) (Iter B0 n) (Iter L0 n)))=(15+n)*(76+n) ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed (stage n).w (Iter L0 n)))+1=(15+n)*(76+n) ∧
    Module.finrank ℝ (vectorSpan ℝ (fullBody (Iter A0 n) (Iter B0 n) (Iter L0 n)))+1=
      (1+(15+n)*(11+n))*(1+(76+n)*(11+n))∧
    Module.finrank ℝ (vectorSpan ℝ (fullFace (stage n).w (Iter L0 n)))+2=
      (1+(15+n)*(11+n))*(1+(76+n)*(11+n))∧
    IsGreatest (scoreMap (realW (stage n).w) '' localBody (Iter A0 n) (Iter B0 n) (Iter L0 n)) (11+n:ℝ) ∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' fullBody (Iter A0 n) (Iter B0 n) (Iter L0 n)) (11+n:ℝ) ∧
    ququart (stageP n)∧noSignal (stageP n)∧
    fullScore (stage n).w (stageP n)=12+n∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' {p:Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)|finiteQuantum p}) (12+n:ℝ)∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' {p:Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)|noSignal p}) (12+n:ℝ)∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' {p:Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)|normalised p}) (12+n:ℝ)∧
    (∀S:Set (Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)),stageP n∈S→(∀p∈S,normalised p)→
       IsGreatest (fullScore (stage n).w '' S) (12+n:ℝ)):=
  ordinary_sharp_from base_ordinary_normal n
#print axioms ordinary_excess_three_facets
end
end OrdinaryExcess
