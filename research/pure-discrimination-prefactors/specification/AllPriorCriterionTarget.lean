module
public import ConnectedCriterionTarget
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators Topology
open Filter Set Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

/-!
Literal source specification of the arbitrary-prior, arbitrary-component
classification established mathematically in ALL-PRIORS-MAX-GRAPH-
CLASSIFICATION.md. This defines a target Prop; no proof is asserted.
Complex Gram factors with columns equal within each active component
represent the PSD coefficient matrices on component indices.
-/
variable {m d:ℕ}

def sameComponent (Γ:Gram m)(r:ℝ)(i j:Fin m):Prop :=
  Relation.ReflTransGen (overlapEdge Γ r) i j

def componentClosed (Γ:Gram m)(r:ℝ)(A:Finset (Fin m)):Prop :=
  ∀i j,sameComponent Γ r i j→(i∈A↔j∈A)

abbrev SignState (m:ℕ):=Finset (Fin m) × (Fin m→Fin m→Bool)

def stateActive (s:SignState m):Finset (Fin m):=s.1
def stateSign (s:SignState m)(i j:Fin m):Bool:=s.2 i j

def edgeInitialScale (p:Prior m)(i j:Fin m):ℝ:=
  (p i+p j)/(2*Real.sqrt (p i)*Real.sqrt (p j))

def edgeScale (p:Prior m)(r:ℝ)(b:ℕ)(i j:Fin m):ℝ:=
  let c:=edgeInitialScale p i j/r^b
  c+Real.sqrt (c^2-1)

/-- Valid positive relative posterior shape. Independent common
positive scales on active components cancel in the Gram cone. -/
def validSignShape (Γ:Gram m)(r:ℝ)(p:Prior m)(b:ℕ)
    (s:SignState m)(v:Prior m):Prop:=
  (stateActive s).Nonempty ∧ componentClosed Γ r (stateActive s) ∧
  (∀i,i∈stateActive s→0<v i) ∧ (∀i,i∉stateActive s→v i=1) ∧
  (∀i j,¬(i∈stateActive s∧j∈stateActive s∧overlapEdge Γ r i j)→
    stateSign s i j=false) ∧
  (∀i j,i∈stateActive s→overlapEdge Γ r i j→
    if stateSign s i j then v i=edgeScale p r b i j*v j
    else v j=edgeScale p r b i j*v i)

/-- A child factor is a Gram factor of at most m rows, with columns
constant on each surviving component. The zero factor contributes
no outcomes, so only nonzero factors need valid child states. -/
def signGramCone (Γ:Gram m)(r:ℝ)(p:Prior m)(b:ℕ)
    (A:Finset (Fin m))(u:Prior m)(B:Finset (SignState m)):Prop:=
  ∃v:SignState m→Prior m,
  ∃F:SignState m→Matrix (Fin m) (Fin m) ℂ,
    (∀t∈B,(F t≠0)→stateActive t⊆A ∧ validSignShape Γ r p (b+1) t (v t)) ∧
    (∀t∈B,∀a i:Fin m,i∉stateActive t→F t a i=0) ∧
    (∀t∈B,∀a i j:Fin m,sameComponent Γ r i j→F t a i=F t a j) ∧
    (∀i j:Fin m,i∈A→j∈A→
      Γ i j=∑t∈B,(∑a:Fin m,star (F t a i)*F t a j)*
          ((v t i/u i*(v t j/u j):ℝ):ℂ))

def signStep (Γ:Gram m)(r:ℝ)(p:Prior m)(b:ℕ)
    (s:SignState m)(B:Finset (SignState m)):Prop:=
  ∃u:Prior m,validSignShape Γ r p b s u∧
    signGramCone Γ r p b (stateActive s) u B

def signFilter (Γ:Gram m)(r:ℝ)(p:Prior m)(b:ℕ)
    (B:Finset (SignState m)):Finset (SignState m):=by
  classical
  exact Finset.univ.filter (fun s=>signStep Γ r p b s B)

def signTailStable (Γ:Gram m)(r:ℝ)(p:Prior m)(b₀:ℕ):Prop:=
  ∀b≥b₀,∀B:Finset (SignState m),
    signFilter Γ r p b B=signFilter Γ r p b₀ B

def signTailViable (Γ:Gram m)(r:ℝ)(p:Prior m)(b₀:ℕ):
    Finset (SignState m):=by
  classical
  exact (signFilter Γ r p b₀)^[Fintype.card (SignState m)] Finset.univ

def signBackward (Γ:Gram m)(r:ℝ)(p:Prior m):
    ℕ→ℕ→Finset (SignState m)→Finset (SignState m)
  | 0,_,B=>B
  | l+1,b,B=>signFilter Γ r p b (signBackward Γ r p l (b+1) B)

/-- Finite criterion with phase gauge and eventual stationarity.
The root uses the actual positive prior amplitudes. -/
def acceptsSignCone (Γ:Gram m)(r:ℝ)(p:Prior m):Prop:=
  ∃ζ:Fin m→ℂ,(∀i,‖ζ i‖=1) ∧
    (∀i j,sameComponent Γ r i j→
      0<(phaseGram Γ ζ i j).re ∧ (phaseGram Γ ζ i j).im=0) ∧
    ∃b₀:ℕ,1≤b₀ ∧
      signTailStable (phaseGram Γ ζ) r p b₀ ∧
      signGramCone (phaseGram Γ ζ) r p 0 Finset.univ
        (fun i=>Real.sqrt (p i))
        (signBackward (phaseGram Γ ζ) r p (b₀-1) 1
          (signTailViable (phaseGram Γ ζ) r p b₀))

def allPriorRawLocal [NeZero m](ψ:Fin m→Hilbert d)(p:Prior m)(r:ℝ)(N:ℕ):ℝ:=
  sInf (Set.range (fun P:MatrixPlan ψ N p=>matrixTotal mapError P/r^(2*N)))

def allPriorRawCollective [NeZero m](ψ:Fin m→Hilbert d)(p:Prior m)(r:ℝ)(N:ℕ):ℝ:=
  sInf (Set.range (fun E:Σ k:ℕ,PhysicalPOVM (Fintype.card (Fin N→Fin d)) k=>
    (∑y:Fin E.1,mapError (actualPosterior E.2 (tensorPowerKet N ψ) p y))/r^(2*N)))

def allPriorPrefixSat (ψ:Fin m→Hilbert d)(p:Prior m)(r:ℝ):Prop:=
  ∀N:ℕ,∃P:MatrixPlan ψ N p,
    matrixTotal (edgeHarmonic (actualGram ψ) r) P=
      r^(2*N)*edgeHarmonic (actualGram ψ) r p

/-- Integer-power metric on each connected component separately.
Cross-component phases and magnitudes are unconstrained here. -/
def componentPowerMetric (Γ:Gram m)(r:ℝ):Prop:=
  ∃ζ:Fin m→ℂ,∃D:Fin m→Fin m→ℕ,
    (∀i,‖ζ i‖=1) ∧ (∀i,D i i=0) ∧
    (∀i j,sameComponent Γ r i j→i≠j→0<D i j) ∧
    (∀i j,sameComponent Γ r i j→D i j=D j i) ∧
    (∀i j k,sameComponent Γ r i j→sameComponent Γ r j k→
      D i k≤D i j+D j k) ∧
    (∀i j,overlapEdge Γ r i j→D i j=1) ∧
    (∀i j,sameComponent Γ r i j→phaseGram Γ ζ i j=((r^(D i j):ℝ):ℂ))

/-- Complete proposed raw POVM equality-versus-strict-gap theorem.
The cofinal epsilon condition is the ratio-one subsequential
condition; the final implication records a genuine positive gap
on rejection, not merely failed convergence. No Lean proof claim. -/
def AllPriorRatioOneStatement [NeZero m]
    (ψ:Fin m→Hilbert d)(p:Prior m)(r:ℝ):Prop:=
  let Γ:=actualGram ψ
  let Cstar:=edgeHarmonic Γ r p
  let ratio:=fun N:ℕ=>allPriorRawLocal ψ p r N/allPriorRawCollective ψ p r N
  2≤m ∧ (∀i,‖ψ i‖=1) ∧ (∀i,0<p i) ∧ mass p=1 ∧ maxOverlap Γ r →
    Tendsto (allPriorRawCollective ψ p r) atTop (𝓝 Cstar) ∧
    ((∀ε:ℝ,0<ε→∀N₀:ℕ,∃N≥N₀,ratio N<1+ε) ↔ Tendsto ratio atTop (𝓝 1)) ∧
    (Tendsto ratio atTop (𝓝 1) ↔ allPriorPrefixSat ψ p r) ∧
    (allPriorPrefixSat ψ p r ↔ acceptsSignCone Γ r p) ∧
    (acceptsSignCone Γ r p→componentPowerMetric Γ r) ∧
    (¬acceptsSignCone Γ r p→∃δ:ℝ,0<δ∧∃N₀:ℕ,∀N≥N₀,1+δ≤ratio N)

end PurePrefactor
end
