module
public import CycleMaximum
public import PivotNormal
@[expose] public section
namespace GammaDelta
open Finset SimpleGraph
noncomputable section
set_option linter.unusedSectionVars false

/-- A finite multigraph has vertex labels Fin v and edge labels Fin e;
the endpoint map may contain loops and repeated unordered pairs.
The simple underlying spanning graph of the selected edge set retains
every vertex, including isolated vertices. -/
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

theorem cycle_spanGraph {n:ℕ}(S:Finset (CycleVertex n)):
    spanGraph (edgeIndex (n:=n)) S=cutGraph S := by
  ext u v
  rw [spanGraph,SimpleGraph.fromEdgeSet_adj]
  change ((∃i∈S,edgeIndex i=s(u,v)) ∧ u≠v) ↔ (cutGraph S).Adj u v
  have he: s(u,v)∈(cutGraph S).edgeSet ↔ ∃ i∈S,edgeIndex i=s(u,v) := by
    rw [cutGraph_edgeSet]
    rfl
  have hu:s(u,v)∈(cutGraph S).edgeSet ↔ (cutGraph S).Adj u v := mem_edgeSet (cutGraph S)
  rw [←he,hu]
  exact ⟨fun h=>h.1,fun h=>⟨h,h.ne⟩⟩

theorem cycle_edge_notDiag {n:ℕ}(i:CycleVertex n):¬(edgeIndex i).IsDiag := by
  rw [edgeIndex,Sym2.mk_isDiag_iff]
  intro h
  have hh:=congrArg (·+1) h
  rw [sub_add_cancel] at hh
  have he:(0:CycleVertex n)=1:=add_left_cancel ((add_zero i).trans hh)
  exact zero_ne_one he

theorem cycle_gammaFeasible {n:ℕ}{Γ:Type*}[AddCommGroup Γ](g:CycleVertex n→Γ)
    (hg:Function.Injective g)(S:Finset (CycleVertex n)):
    gammaFeasible (edgeIndex (n:=n)) (cycleLabels g) S↔cycleFeasible g S := by
  have hzero (x:CycleVertex n):
      ¬(∀ y,(cutGraph S).Reachable x y→cycleLabels g y=0):=by
    intro hz
    exact labels_nonzero hg x (hz x .rfl)
  unfold gammaFeasible acyclicEdges cycleFeasible
  rw [cycle_spanGraph,cycle_spanGraph]
  constructor
  · rintro ⟨h,hs⟩
    exact ⟨h.2.2,fun x=>(hs x).1.resolve_right (hzero x)⟩
  · rintro ⟨ha,hs⟩
    refine ⟨⟨fun i _=>cycle_edge_notDiag i,(edgeIndex_injective n).injOn,ha⟩,?_⟩
    intro x
    exact ⟨Or.inl (hs x),fun h=>False.elim (hzero x h)⟩

theorem allGamma_cycle {Γ K:Type*}[AddCommGroup Γ][Field K]
    (h:allGammaGraphicRepresentable Γ K){n:ℕ}(g:CycleVertex n→Γ)(hg:Function.Injective g):
    Represented K (CycleVertex n) (cycleFeasible g) := by
  have hh:=h (n+3) (n+3) (edgeIndex (n:=n)) (cycleLabels g) ∅
  have he (S:Finset (CycleVertex n)):symDiff S ∅=S := by simp [symDiff]
  simp_rw [he,cycle_gammaFeasible g hg] at hh
  exact hh

#print axioms allGamma_cycle
end
end GammaDelta
