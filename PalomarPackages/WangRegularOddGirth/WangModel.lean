module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace WangRegular
open Matrix Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [hFV : Fintype V] [hDV : DecidableEq V]

def oddGirthAtLeast (G:SimpleGraph V) (g:ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → g ≤ p.length

lemma adjHermitian (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix

def graphMin (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] : ℝ :=
  ⨅ i:V,(adjHermitian G).eigenvalues i

lemma graphMin_le_eig (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] (i:V) :
    graphMin G≤(adjHermitian G).eigenvalues i :=
  ciInf_le (Finite.bddBelow_range _) i

lemma graphMin_le_of_eigen (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] (t:ℝ)
    (x:V→ℝ) (hx:x≠0) (he:G.adjMatrix ℝ *ᵥ x=t•x) : graphMin G≤t := by
  have hs:t∈spectrum ℝ (G.adjMatrix ℝ):=by
    rw [←Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
    apply Module.End.hasEigenvector_iff.mpr
    refine ⟨?_,hx⟩
    rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply]
    exact he
  rw [(adjHermitian G).spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i,rfl⟩:=hs
  exact graphMin_le_eig G i

lemma graphMin_le_degree (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] [Nonempty V]
    (d:ℕ) (hr:∀v,G.degree v=d) : graphMin G≤d := by
  let x:V→ℝ:=fun _=>1
  have hx:x≠0:=by
    intro h
    obtain ⟨v⟩:=‹Nonempty V›
    have hh:=congrArg (fun f:V→ℝ=>f v) h
    norm_num [x] at hh
  apply graphMin_le_of_eigen G d x hx
  funext v
  change (G.adjMatrix ℝ *ᵥ Function.const V 1) v=(d:ℝ)*1
  rw [SimpleGraph.adjMatrix_mulVec_const_apply,hr v]

def regularRatio (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] (d:ℕ) : ℝ :=
  ((d:ℝ)+graphMin G)/(Fintype.card V:ℝ)

/-- Actual source supremum over all finite, nonempty regular simple graphs.
Finite vertex types may be relabelled by Fin n, so this is no restriction. -/
def regularValues (g:ℕ) : Set ℝ := by
  classical
  exact {x | ∃ n:ℕ,0<n ∧ ∃ G:SimpleGraph (Fin n),∃ d:ℕ,
    (∀v,G.degree v=d) ∧ oddGirthAtLeast G g ∧ x=regularRatio G d}

def regularGamma (g:ℕ) : ℝ := sSup (regularValues g)

lemma regular_mem {n g d:ℕ} (hn:0<n) (G:SimpleGraph (Fin n)) [ins : DecidableRel G.Adj]
    (hr:∀v,G.degree v=d) (hodd:oddGirthAtLeast G g) :
    regularRatio G d∈regularValues g := by
  classical
  have hi:ins = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst ins
  exact ⟨n,hn,G,d,hr,hodd,rfl⟩

lemma regularValues_bdd (g:ℕ) : BddAbove (regularValues g) := by
  classical
  refine ⟨2,?_⟩
  rintro x ⟨n,hn,G,d,hr,_,rfl⟩
  let : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  have hmin:=graphMin_le_degree G d hr
  have hdeg:=G.degree_lt_card_verts ⟨0,hn⟩
  rw [hr,Fintype.card_fin] at hdeg
  unfold regularRatio
  rw [Fintype.card_fin]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
  have hd:(d:ℝ)≤n:=by exact_mod_cast hdeg.le
  linarith

lemma regularValues_nonempty (g:ℕ) : (regularValues g).Nonempty := by
  classical
  refine ⟨regularRatio (⊥:SimpleGraph (Fin 1)) 0,regular_mem (by decide) _ ?_ ?_⟩
  · intro v; simp
  · intro v p hp
    exact ((SimpleGraph.isAcyclic_bot p) hp).elim

lemma le_regularGamma {n g d:ℕ} (hn:0<n) (G:SimpleGraph (Fin n)) [hAdj : DecidableRel G.Adj]
    (hr:∀v,G.degree v=d) (hodd:oddGirthAtLeast G g) :
    regularRatio G d≤regularGamma g :=
  le_csSup (regularValues_bdd g) (regular_mem hn G hr hodd)

#print axioms le_regularGamma
end
end WangRegular
