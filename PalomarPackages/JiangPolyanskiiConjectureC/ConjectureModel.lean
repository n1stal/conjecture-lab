module
public import SourceModel
@[expose] public section
namespace JiangPolyanskii
noncomputable section

/-- The order is the minimum size of a finite graph of spectral radius t.
If none exists, the infimum is zero in Nat; natural-number division by zero
then gives precisely the source's convention |V|/∞=0. For a positive
spectral radius the feasible orders are positive. -/
def spectralOrder (t:ℝ):ℕ :=
  sInf {n:ℕ | ∃ G:SimpleGraph (Fin n), ∃ d:DecidableRel G.Adj,@graphRadius (Fin n) _ _ G d t}

def ConjectureC : Prop :=
  ∀ t:ℝ,0<t →
  ∃ m:ℕ,∃ sizes:Fin m→ℕ, ∃ H:(i:Fin m)→SimpleGraph (Fin (sizes i)),
  (∀ i,∃ d:DecidableRel (H i).Adj,∃ r:ℝ,
    @graphRadius (Fin (sizes i)) _ _ (H i) d r ∧ t<r) ∧
  ∀ (V:Type) (f:Fintype V) (e:DecidableEq V) (G:SimpleGraph V) (d:DecidableRel G.Adj),
    G.Connected → (∀ i,¬@contained V (Fin (sizes i)) (H i) G) →
    @graphSecond V f e G d t →
    @multiplicity V f e G d t≤@Fintype.card V f/spectralOrder t

lemma spectralOrder_zero : spectralOrder lambdaMinus=0:=by
  unfold spectralOrder
  have h:{n:ℕ | ∃G:SimpleGraph (Fin n),∃d:DecidableRel G.Adj,@graphRadius (Fin n) _ _ G d lambdaMinus}=∅:=by
    ext n
    constructor
    · rintro ⟨G,d,hG⟩;let :=d;exact (no_graph_radius G hG).elim
    · simp
  rw [h,Nat.sInf_empty]

#print axioms spectralOrder_zero
end
end JiangPolyanskii
