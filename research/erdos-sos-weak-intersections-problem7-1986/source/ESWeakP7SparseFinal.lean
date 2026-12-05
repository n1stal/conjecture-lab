module
public import ESWeakP7SparseIndependent
public import ESWeakP7SparseSample

@[expose] public section
namespace ErdosSos1986.P7
open Finset

/-- Elementary sparse-neighborhood independence, in the precise integer
form needed by all slabs of the Erdős--Sós P7 counterexample. -/
theorem sparse_independent {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (S:Finset α) (D K d ell:ℕ)
    (hU:Uniform 2 G) (hdeg:∀v∈S,(neighbors G S v).card≤D)
    (htri:4*triangleCount G S≤S.card*K^2) (hDK:4*D≤d*K)
    (hK:0<K) (hd:0<d) (hell:2^(2*ell)≤d):
    ∃ I⊆S,Independent G I∧S.card*ell≤16*K*d*I.card:=by
  obtain ⟨J,hJ,hT,hDj,hCard⟩:=sample_triangle_free hU S D K d hdeg htri hDK hK hd
  obtain ⟨I,hI,hInd,hSize⟩:=triangle_free_independent hU J ell d hT hDj hell
  refine ⟨I,hI.trans hJ,hInd,?_⟩
  calc
    _≤(2*K*J.card)*ell:=Nat.mul_le_mul_right _ hCard
    _=2*K*(J.card*ell):=by ring
    _≤2*K*(8*d*I.card):=Nat.mul_le_mul_left _ hSize
    _=_:=by ring

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.sparse_independent
