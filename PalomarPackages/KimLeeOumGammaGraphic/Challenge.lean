module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Option
@[expose] public section
namespace GammaDelta
open Matrix Finset SimpleGraph
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

def componentSum {V Γ:Type*} [hFV:Fintype V] [hΓ:AddCommMonoid Γ] (G:SimpleGraph V) (γ:V→Γ) (v:V) : Γ := by
  classical
  exact ∑ w∈univ.filter (G.Reachable v), γ w

section
variable {K E : Type*} [hK:Field K] [hFE:Fintype E] [hDE:DecidableEq E]
def principal (A:Matrix E E K) (S:Finset E) : Matrix S S K :=
  A.submatrix Subtype.val Subtype.val
end

section
variable {K E:Type*}[hK:Field K][hFE:Fintype E][hDE:DecidableEq E]
def symDiff (S X:Finset E):Finset E := (S\X)∪(X\S)
end

universe uK uE
def Represented (K:Type uK) (E:Type uE)[hK:Field K][_hFE:Fintype E][hDE:DecidableEq E](P:Finset E→Prop):Prop :=
  ∃ A:Matrix E E K,∃X:Finset E,
    (Aᵀ=A∨Aᵀ= -A) ∧ ∀ S:Finset E,P S↔(principal A (symDiff S X)).det≠0

def spanGraph {v e:ℕ}(ends:Fin e→Sym2 (Fin v))(S:Finset (Fin e)):SimpleGraph (Fin v) :=
  SimpleGraph.fromEdgeSet (ends '' (↑S:Set (Fin e)))

/-- Multigraph acyclicity is equivalent to absence of selected loops,
absence of parallel selected edges, and acyclicity of the underlying
simple graph. This definition accounts for cycles of lengths one and two. -/
def acyclicEdges {v e:ℕ}(ends:Fin e→Sym2 (Fin v))(S:Finset (Fin e)):Prop :=
  (∀i∈S,¬(ends i).IsDiag) ∧ Set.InjOn ends (S:Set (Fin e)) ∧ (spanGraph ends S).IsAcyclic

/-- Literal G1/G2 from §3: every component has nonzero label sum or
all-zero labels, and in the latter case it is already a full component
of the original graph. Reachability equality expresses that component
condition exactly. -/
def gammaFeasible {v e:ℕ}{Γ:Type*}[hΓ:AddCommGroup Γ]
    (ends:Fin e→Sym2 (Fin v))(γ:Fin v→Γ)(S:Finset (Fin e)):Prop :=
  acyclicEdges ends S ∧
    ∀x:Fin v,
      (componentSum (spanGraph ends S) γ x≠0 ∨
        ∀ y,(spanGraph ends S).Reachable x y→γ y=0) ∧
      ((∀ y,(spanGraph ends S).Reachable x y→γ y=0)→
        ∀ y,(spanGraph ends S).Reachable x y↔(spanGraph ends univ).Reachable x y)

/-- Every finite Γ-graphic delta-matroid is representable, with arbitrary
finite multigraph and arbitrary feasible-set twist, precisely as §3. -/
def allGammaGraphicRepresentable (Γ K:Type*)[hΓ:AddCommGroup Γ][hK:Field K]:Prop :=
  ∀ (v e:ℕ)(ends:Fin e→Sym2 (Fin v))(γ:Fin v→Γ)(X:Finset (Fin e)),
    Represented K (Fin e) (fun S=>gammaFeasible ends γ (symDiff S X))

theorem gamma_graphic_cardinality_necessity (Γ K:Type*) [hΓ:AddCommGroup Γ] [hFΓ:Fintype Γ]
    [hK:Field K] [hFK:Fintype K] (h:allGammaGraphicRepresentable Γ K) :
    Fintype.card Γ≤Fintype.card K+1 := by
  sorry

theorem kim_lee_oum_conj19_missing_necessity (Γ K:Type*) [hΓ:AddCommGroup Γ] [hFΓ:Fintype Γ]
    [hK:Field K] [hFK:Fintype K] (p k ell:ℕ) (hp:2≤p) (hell:1≤ell)
    (hΓ:Fintype.card Γ=p^k) (hK:Fintype.card K=p^ell)
    (h:allGammaGraphicRepresentable Γ K) : k≤ell := by
  sorry

end
end GammaDelta
