module
public import Conjugate
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section
namespace JiangPolyanskii
open Matrix
variable {V W:Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [DecidableEq V] in
lemma adj_hermitian (G:SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix)

noncomputable def graphEig (G:SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V)→ℝ := (adj_hermitian G).eigenvalues₀

lemma graphEig_antitone (G:SimpleGraph V) [DecidableRel G.Adj] : Antitone (graphEig G) :=
  (adj_hermitian G).eigenvalues₀_antitone

def graphRadius (G:SimpleGraph V) [DecidableRel G.Adj] (t:ℝ) : Prop :=
  (∃ j:Fin (Fintype.card V),graphEig G j=t) ∧ ∀ j:Fin (Fintype.card V),graphEig G j≤t

def graphSecond (G:SimpleGraph V) [DecidableRel G.Adj] (t:ℝ) : Prop :=
  ∃ j:Fin (Fintype.card V), j.val=1 ∧ graphEig G j=t

/-- Non-induced containment, exactly as in the source conjecture. -/
def contained (H:SimpleGraph W) (G:SimpleGraph V) : Prop :=
  ∃ f:W↪V,∀ x y:W,H.Adj x y→G.Adj (f x) (f y)

lemma eig_range_spectrum (G:SimpleGraph V) [DecidableRel G.Adj] :
    Set.range (graphEig G)=spectrum ℝ (G.adjMatrix ℝ) := by
  rw [(adj_hermitian G).spectrum_real_eq_range_eigenvalues]
  unfold graphEig Matrix.IsHermitian.eigenvalues
  ext t
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) j,by simp⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm j,rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma adj_matrix_rat_map (G:SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℚ).map (algebraMap ℚ ℝ)=G.adjMatrix ℝ := by
  ext i j
  rw [Matrix.map_apply,SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- The selected irrational eigenvalue has infinite spectral radius order:
no finite simple graph has largest adjacency eigenvalue lambdaMinus. -/
theorem no_graph_radius (G:SimpleGraph V) [DecidableRel G.Adj] :
    ¬graphRadius G lambdaMinus := by
  rintro ⟨⟨j,hj⟩,hmax⟩
  have hm:lambdaMinus∈spectrum ℝ (G.adjMatrix ℝ):=by
    rw [← eig_range_spectrum G]
    exact ⟨j,hj⟩
  rw [←adj_matrix_rat_map G] at hm
  have hp:=rational_matrix_conjugate (G.adjMatrix ℚ) hm
  rw [adj_matrix_rat_map G,←eig_range_spectrum G] at hp
  obtain ⟨k,hk⟩:=hp
  have h:=hmax k
  rw [hk] at h
  exact (not_le_of_gt lambda_order.2) h

/-- Literal graph eigenvalue multiplicity, counted in the ordered Hermitian list. -/
noncomputable def multiplicity (G:SimpleGraph V) [DecidableRel G.Adj] (t:ℝ):ℕ := by
  classical
  exact (Finset.univ.filter fun j:Fin (Fintype.card V)=>graphEig G j=t).card

lemma second_mult_pos (G:SimpleGraph V) [DecidableRel G.Adj] {t:ℝ}
    (h:graphSecond G t) : 0<multiplicity G t := by
  classical
  obtain ⟨j,_,hj⟩:=h
  exact Finset.card_pos.mpr ⟨j,by simp [hj]⟩

#print axioms no_graph_radius
#print axioms second_mult_pos
end JiangPolyanskii
