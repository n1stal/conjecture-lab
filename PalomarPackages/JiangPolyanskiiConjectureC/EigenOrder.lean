module
public import SourceModel
@[expose] public section
namespace JiangPolyanskii
open Matrix WithLp
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma matrix_eigen_mem_spectrum (A:Matrix V V ℝ) (x:V→ℝ) (t:ℝ)
    (hn:x≠0) (he:A *ᵥ x=t•x) : t∈spectrum ℝ A := by
  rw [←Matrix.spectrum_toLin']
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
  apply Module.End.hasEigenvector_iff.mpr
  refine ⟨?_,hn⟩
  rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply]
  exact he

lemma graph_eigen_mem_list (G:SimpleGraph V) [DecidableRel G.Adj]
    (x:V→ℝ) (t:ℝ) (hn:x≠0) (he:G.adjMatrix ℝ *ᵥ x=t•x) :
    ∃ j:Fin (Fintype.card V),graphEig G j=t := by
  have hs:=matrix_eigen_mem_spectrum (G.adjMatrix ℝ) x t hn he
  rw [←eig_range_spectrum G] at hs
  exact hs

noncomputable def graphEigenBasis (G:SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V)→EuclideanSpace ℝ V :=
  fun j=>(adj_hermitian G).eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)

lemma graphEigenBasis_indep (G:SimpleGraph V) [DecidableRel G.Adj] :
    LinearIndependent ℝ (graphEigenBasis G) :=
  (adj_hermitian G).eigenvectorBasis.toBasis.linearIndependent.comp _
    (Fintype.equivOfCardEq (Fintype.card_fin _)).injective

lemma graphEigenBasis_eig (G:SimpleGraph V) [DecidableRel G.Adj] (j:Fin (Fintype.card V)):
    G.adjMatrix ℝ *ᵥ ⇑(graphEigenBasis G j) = graphEig G j • ⇑(graphEigenBasis G j) := by
  unfold graphEigenBasis graphEig
  simpa [Matrix.IsHermitian.eigenvalues] using
    (adj_hermitian G).mulVec_eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)

lemma graphEigenBasis_nonzero (G:SimpleGraph V) [DecidableRel G.Adj] (j:Fin (Fintype.card V)) :
    (⇑(graphEigenBasis G j):V→ℝ)≠0 := by
  exact (ofLp_eq_zero 2).ne.2 ((graphEigenBasis_indep G).ne_zero j)

/-- The upper eigenvalue has a one-dimensional eigenspace above the target;
the target itself is an eigenvalue. This identifies the ordered second entry
of the actual Mathlib Hermitian eigenvalue list, not merely a spectral root. -/
theorem second_from_split (G:SimpleGraph V) [DecidableRel G.Adj]
    (u v:V→ℝ) (hu:u≠0) (hv:v≠0)
    (lam mu:ℝ) (hmu:lam<mu)
    (huEig:G.adjMatrix ℝ *ᵥ u=mu•u)
    (hvEig:G.adjMatrix ℝ *ᵥ v=lam•v)
    (hUpper:∀ (x:V→ℝ) (t:ℝ), x≠0 → G.adjMatrix ℝ *ᵥ x=t•x → lam<t →
      ∃ a:ℝ,x=a•u) :
    graphSecond G lam := by
  obtain ⟨j,hj⟩:=graph_eigen_mem_list G u mu hu huEig
  obtain ⟨k,hk⟩:=graph_eigen_mem_list G v lam hv hvEig
  have hmono:=graphEig_antitone G
  have hjk:j<k:=by
    by_contra h
    have hle:=hmono (le_of_not_gt h)
    rw [hj,hk] at hle
    linarith
  let j0:Fin (Fintype.card V):=⟨0,by omega⟩
  let j1:Fin (Fintype.card V):=⟨1,by omega⟩
  have hkl:j1≤k:=by change 1≤k.val;omega
  have hl:lam≤graphEig G j1:=by simpa [hk] using hmono hkl
  have hu':graphEig G j1≤lam:=by
    by_contra h
    have h1:lam<graphEig G j1:=lt_of_not_ge h
    have h01:j0≤j1:=by change 0≤1;omega
    have h0:=h1.trans_le (hmono h01)
    obtain ⟨a,ha⟩:=hUpper (graphEigenBasis G j0) (graphEig G j0)
      (graphEigenBasis_nonzero G j0) (graphEigenBasis_eig G j0) h0
    obtain ⟨b,hb⟩:=hUpper (graphEigenBasis G j1) (graphEig G j1)
      (graphEigenBasis_nonzero G j1) (graphEigenBasis_eig G j1) h1
    have ha0:a≠0:=by
      intro he
      exact (graphEigenBasis_nonzero G j0) (by simp [ha,he])
    have hb0:b≠0:=by
      intro he
      exact (graphEigenBasis_nonzero G j1) (by simp [hb,he])
    have heq:b•graphEigenBasis G j0=a•graphEigenBasis G j1:=by
      apply_fun ofLp
      · rw [ofLp_smul,ofLp_smul]
        rw [ha,hb,smul_smul,smul_smul,mul_comm]
      · exact ofLp_injective 2
    have he: j0=j1:=(graphEigenBasis_indep G).eq_of_smul_apply_eq_smul_apply b a j0 j1 hb0 heq
    have hval:=congrArg Fin.val he
    change 0=1 at hval
    omega
  exact ⟨j1,rfl,le_antisymm hu' hl⟩

#print axioms second_from_split
end JiangPolyanskii
