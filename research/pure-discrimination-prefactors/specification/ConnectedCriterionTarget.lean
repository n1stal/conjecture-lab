module
public import PureActualSolution
public import Mathlib.Logic.Relation

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators Topology
open Filter Set Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
A source specification, not a formally proved declaration. The proof
currently lives in CONNECTED-MAX-GRAPH-CRITERION.md, with independent
mathematical audit. This file states the connected-graph classification
using the literal raw physical matrix model of PureActualSolution.
-/

variable {m d:ℕ}

def overlapEdge (Γ:Gram m)(r:ℝ)(i j:Fin m):Prop:=i≠j ∧ ‖Γ i j‖=r

def maxOverlap (Γ:Gram m)(r:ℝ):Prop:=
  0<r ∧ r<1 ∧
  (∀i j,i≠j→‖Γ i j‖≤r) ∧ ∃i j,overlapEdge Γ r i j

def connectedOverlap (Γ:Gram m)(r:ℝ):Prop:=
  ∀i j,Relation.ReflTransGen (overlapEdge Γ r) i j

def edgeHarmonic (Γ:Gram m)(r:ℝ)(p:Prior m):ℝ := by
  classical
  exact (∑i:Fin m,∑j:Fin m,if overlapEdge Γ r i j then harm (p i) (p j) else 0)/2

def finiteExactSaturation [NeZero m](ψ:Fin m→Hilbert d)(r:ℝ):Prop:=
  ∀N:ℕ,∃P:MatrixPlan ψ N (uniformPrior m),
    matrixTotal (edgeHarmonic (actualGram ψ) r) P=
      r^(2*N)*edgeHarmonic (actualGram ψ) r (uniformPrior m)

abbrev Height (m:ℕ):=Fin m→Fin m

def normalizedHeight (Γ:Gram m)(r:ℝ)(h:Height m):Prop:=
  (∃i,h i=0) ∧ ∀i j,overlapEdge Γ r i j→
    ((h i).val=(h j).val+1 ∨ (h j).val=(h i).val+1)

def heightSet (Γ:Gram m)(r:ℝ):Finset (Height m):=by
  classical
  exact Finset.univ.filter (normalizedHeight Γ r)

def heightScale (r:ℝ)(n:ℕ):ℝ :=
  (r^n)⁻¹+Real.sqrt (((r^n)⁻¹)^2-1)

def coneRow (r:ℝ)(n:ℕ)(h g:Height m)(i:Fin m):ℝ :=
  heightScale r (n+1)^(g i).val / heightScale r n^(h i).val

def coneStep (Γ:Gram m)(r:ℝ)(n:ℕ)(h:Height m)(B:Finset (Height m)):Prop:=
  ∃c:Height m→ℝ,(∀g,c g≥0) ∧
    ∀i j:Fin m,Γ i j=((∑g∈B,c g*coneRow r n h g i*coneRow r n h g j:ℝ):ℂ)

def coneFilter (Γ:Gram m)(r:ℝ)(n:ℕ)(B:Finset (Height m)):Finset (Height m):=by
  classical
  exact (heightSet Γ r).filter (fun h=>coneStep Γ r n h B)

def tailStable (Γ:Gram m)(r:ℝ)(n₀:ℕ):Prop:=
  ∀n≥n₀,∀B:Finset (Height m),coneFilter Γ r n B=coneFilter Γ r n₀ B

/-- Iterate the finite monotone map once for every possible normalized
height (a conservative cardinality bound). -/
def tailViable (Γ:Gram m)(r:ℝ)(n₀:ℕ):Finset (Height m):=
  (coneFilter Γ r n₀)^[Fintype.card (Height m)] (heightSet Γ r)

def coneBackward (Γ:Gram m)(r:ℝ):
    ℕ→ℕ→Finset (Height m)→Finset (Height m)
  | 0,_,B=>B
  | l+1,n,B=>coneFilter Γ r n (coneBackward Γ r l (n+1) B)

def phaseGram (Γ:Gram m)(ζ:Fin m→ℂ):Gram m :=
  fun i j=>star (ζ i)*ζ j*Γ i j

/-- The actual finite cone-viability criterion of the mathematical
manuscript, including an explicit eventual-stationarity witness. -/
def acceptsCone [NeZero m](Γ:Gram m)(r:ℝ):Prop:=
  ∃ζ:Fin m→ℂ,
    (∀i,‖ζ i‖=1) ∧ (∀i j,0<(phaseGram Γ ζ i j).re ∧ (phaseGram Γ ζ i j).im=0) ∧
    ∃n₀:ℕ,1≤n₀ ∧ tailStable (phaseGram Γ ζ) r n₀ ∧
      coneStep (phaseGram Γ ζ) r 0 (fun _=>0)
        (coneBackward (phaseGram Γ ζ) r (n₀-1) 1 (tailViable (phaseGram Γ ζ) r n₀))

def connectedLosslessMetric (Γ:Gram m)(r:ℝ):Prop:=
  ∃ζ:Fin m→ℂ,∃D:Fin m→Fin m→ℕ,
    (∀i,‖ζ i‖=1) ∧ (∀i,D i i=0) ∧ (∀i j,i≠j→0<D i j) ∧
    (∀i j,D i j=D j i) ∧ (∀i j k,D i k≤D i j+D j k) ∧
    (∀i j,overlapEdge Γ r i j→D i j=1) ∧
    (∀i j,phaseGram Γ ζ i j=((r^(D i j):ℝ):ℂ))

/-- Proposed exact connected-maximum-overlap classification statement.
There is no asserted Lean proof for this definition yet. The
subsequential ratio-one condition uses the cofinal ε property; the
physical inequality L≥E supplies its matching lower bound. -/
def ConnectedRatioOneStatement [NeZero m](ψ:Fin m→Hilbert d)(r:ℝ):Prop:=
  let Γ:=actualGram ψ
  let ratio:=fun N:ℕ=>rawLocalNormalized ψ r N/rawCollectiveNormalized ψ r N
  2≤m ∧ (∀i,‖ψ i‖=1) ∧ maxOverlap Γ r ∧ connectedOverlap Γ r →
    ((∀ε:ℝ,0<ε→∀N₀:ℕ,∃N≥N₀,ratio N<1+ε) ↔
      Tendsto ratio atTop (𝓝 1)) ∧
    (Tendsto ratio atTop (𝓝 1) ↔ finiteExactSaturation ψ r) ∧
    (finiteExactSaturation ψ r ↔ acceptsCone Γ r) ∧
    (acceptsCone Γ r→connectedLosslessMetric Γ r)

end PurePrefactor
end
