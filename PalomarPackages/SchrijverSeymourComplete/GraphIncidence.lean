module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace DeterminantalKneser
open Set Submodule BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E:Type*} [Fintype V] [DecidableEq V]

/-- Endpoint model for an arbitrary finite undirected graph with labelled
edges, allowing parallel edges and loops. Its shadow forgets loops and
merges parallel edges, but the original edge type is retained. -/
def edgeGraph (s t:E→V) (A:Set E) : SimpleGraph V where
  Adj x y := x≠y ∧ ∃e∈A,(s e=x ∧ t e=y)∨(s e=y ∧ t e=x)
  symm := ⟨by
    intro x y h
    obtain ⟨hne,e,he,h⟩:=h
    exact ⟨hne.symm,e,he,h.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

def vertexDiff (x y:V) : V→ℚ := Pi.single x 1-Pi.single y 1

def incidenceVec (s t:E→V) (e:E) : V→ℚ := vertexDiff (s e) (t e)

def incidenceSpan (s t:E→V) (A:Set E) : Submodule ℚ (V→ℚ) :=
  span ℚ (incidenceVec s t '' A)

lemma vertexDiff_refl (x:V) : vertexDiff x x=0:=by simp [vertexDiff]
lemma vertexDiff_symm (x y:V) : vertexDiff y x= -vertexDiff x y:=by unfold vertexDiff; abel
lemma vertexDiff_add (x y z:V) : vertexDiff x y+vertexDiff y z=vertexDiff x z:=by unfold vertexDiff; abel

lemma diff_mem_adj (s t:E→V) (A:Set E) {x y:V} (h:(edgeGraph s t A).Adj x y) :
    vertexDiff x y∈incidenceSpan s t A := by
  obtain ⟨_,e,he,h⟩:=h
  have hmem:incidenceVec s t e∈incidenceSpan s t A:=subset_span ⟨e,he,rfl⟩
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · simpa [incidenceVec,hx,hy] using hmem
  · have h' : vertexDiff y x∈incidenceSpan s t A:=by simpa [incidenceVec,hx,hy] using hmem
    rw [vertexDiff_symm] at h'
    exact neg_mem_iff.mp h'

lemma diff_mem_reachable (s t:E→V) (A:Set E) {x y:V}
    (h:(edgeGraph s t A).Reachable x y) : vertexDiff x y∈incidenceSpan s t A := by
  obtain ⟨p⟩:=h
  induction p with
  | nil => simp [vertexDiff_refl]
  | @cons u v w h p ih =>
    rw [←vertexDiff_add u v w]
    exact add_mem (diff_mem_adj s t A h) ih

lemma comp_same_edge (s t:E→V) (A:Set E) (e:E) (he:e∈A) :
    (edgeGraph s t A).connectedComponentMk (s e)=(edgeGraph s t A).connectedComponentMk (t e) := by
  by_cases h:s e=t e
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
      (show (edgeGraph s t A).Adj (s e) (t e) from ⟨h,e,he,Or.inl ⟨rfl,rfl⟩⟩))

variable (H:SimpleGraph V)

/-- Choose one actual vertex in each connected component. -/
lemma comp_exists (c:H.ConnectedComponent) : ∃v:V,H.connectedComponentMk v=c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨v,rfl⟩

def compRoot (c:H.ConnectedComponent) : V := Classical.choose (comp_exists H c)

lemma compRoot_spec (c:H.ConnectedComponent) : H.connectedComponentMk (compRoot H c)=c :=
  Classical.choose_spec (comp_exists H c)

def nonroot := {v:V // v≠compRoot H (H.connectedComponentMk v)}

instance : Fintype H.ConnectedComponent := Fintype.ofFinite _
instance : Fintype (nonroot H) := by
  classical
  unfold nonroot
  infer_instance

def rootDiff (v:nonroot H) : V→ℚ := vertexDiff v.val (compRoot H (H.connectedComponentMk v.val))

lemma root_ne_nonroot (c:H.ConnectedComponent) (v:nonroot H) :
    compRoot H c≠v.val := by
  intro he
  have hc : H.connectedComponentMk v.val=c := by rw [←he,compRoot_spec]
  exact v.property (by rw [hc,he])

lemma rootDiff_li : LinearIndependent ℚ (rootDiff H) := by
  classical
  rw [linearIndependent_iff']
  intro S g hg i hi
  have h := congrArg (fun x:V→ℚ=>x i.val) hg
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h
  have hdiag (j:nonroot H) : rootDiff H j i.val=if j=i then 1 else 0 := by
    have hne:compRoot H (H.connectedComponentMk j.val)≠i.val:=root_ne_nonroot H _ i
    unfold rootDiff vertexDiff
    simp only [Pi.sub_apply,Pi.single_apply,ite_eq_right (Ne.symm hne),sub_zero]
    by_cases hj:j=i
    · subst j; simp
    · have hv:j.val≠i.val:=fun h=>hj (Subtype.ext h)
      simp [hj,Ne.symm hv]
  simp_rw [hdiag] at h
  simpa [Finset.sum_ite_eq',hi] using h

def nonrootEquiv : V ≃ nonroot H ⊕ H.ConnectedComponent where
  toFun v := if hv:v=compRoot H (H.connectedComponentMk v) then
      Sum.inr (H.connectedComponentMk v) else Sum.inl ⟨v,hv⟩
  invFun v := Sum.elim Subtype.val (compRoot H) v
  left_inv v := by
    dsimp only
    by_cases hv:v=compRoot H (H.connectedComponentMk v)
    · rw [dite_eq_left hv]
      exact hv.symm
    · rw [dite_eq_right hv]
      rfl
  right_inv v := by
    rcases v with i|c
    · dsimp only [Sum.elim]
      rw [dite_eq_right i.property]
      exact congrArg Sum.inl (Subtype.ext rfl)
    · dsimp only [Sum.elim]
      have h:=compRoot_spec H c
      have he:compRoot H c=compRoot H (H.connectedComponentMk (compRoot H c)):=by rw [h]
      rw [dite_eq_left he,h]

lemma rootCard : Fintype.card (nonroot H)+Fintype.card H.ConnectedComponent=Fintype.card V := by
  have hh:=Fintype.card_congr (nonrootEquiv H)
  simpa using hh.symm

lemma rootDiff_mem (s t:E→V) (A:Set E) (v:nonroot (edgeGraph s t A)) :
    rootDiff (edgeGraph s t A) v∈incidenceSpan s t A := by
  unfold rootDiff
  apply diff_mem_reachable
  apply SimpleGraph.ConnectedComponent.exact
  rw [compRoot_spec]

lemma diff_root_mem_span (v:V) :
    vertexDiff v (compRoot H (H.connectedComponentMk v))∈span ℚ (range (rootDiff H)) := by
  by_cases h:v=compRoot H (H.connectedComponentMk v)
  · rw [←h,vertexDiff_refl]
    exact zero_mem _
  · exact subset_span ⟨⟨v,h⟩,rfl⟩

theorem incidenceSpan_eq_root (s t:E→V) (A:Set E) :
    incidenceSpan s t A=span ℚ (range (rootDiff (edgeGraph s t A))) := by
  let H:=edgeGraph s t A
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    have hc : H.connectedComponentMk (s e)=H.connectedComponentMk (t e) :=
      comp_same_edge s t A e he
    have h1:=diff_root_mem_span H (s e)
    have h2:=diff_root_mem_span H (t e)
    rw [←hc] at h2
    have hsub:=sub_mem h1 h2
    have heq:vertexDiff (s e) (compRoot H (H.connectedComponentMk (s e)))-
      vertexDiff (t e) (compRoot H (H.connectedComponentMk (s e)))=incidenceVec s t e:=by
        unfold incidenceVec vertexDiff
        abel
    rwa [heq] at hsub
  · apply span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact rootDiff_mem s t A v

theorem incidenceSpan_rank_add (s t:E→V) (A:Set E) :
    Module.finrank ℚ (incidenceSpan s t A)+Fintype.card (edgeGraph s t A).ConnectedComponent=
      Fintype.card V := by
  rw [incidenceSpan_eq_root,finrank_span_eq_card (rootDiff_li _)]
  exact rootCard _

#print axioms incidenceSpan_rank_add
end
end DeterminantalKneser
