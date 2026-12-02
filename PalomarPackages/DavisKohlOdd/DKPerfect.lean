module
public import DKLattice
@[expose] public section
namespace DK
open Finset BigOperators
def cover {N:ℕ} (M:Finset (Fin N)) : Finset (Fin N) := M ∪ M.image nxt
def PerfectlyMatchable {N:ℕ} (S:Finset (Fin N)) : Prop :=
  ∃ M:Finset (Fin N), Match M ∧ cover M=S
def PerfectSets (N:ℕ) := {S:Finset (Fin N) // PerfectlyMatchable S}
noncomputable instance perfectFintype (N:ℕ) : Fintype (PerfectSets N) := by
  classical
  unfold PerfectSets
  exact Fintype.ofFinite _
lemma mem_cover {N:ℕ} (M:Finset (Fin N)) (i:Fin N) :
    i∈cover M ↔ i∈M ∨ prv i∈M := by
  unfold cover
  rw [mem_union,mem_image]
  constructor
  · intro h
    rcases h with h|⟨j,hj,he⟩
    · exact Or.inl h
    · exact Or.inr (by rw [←he,prv_nxt];exact hj)
  · intro h
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr ⟨prv i,h,nxt_prv _⟩
lemma cover_card {N:ℕ} {M:Finset (Fin N)} (hM:Match M) : (cover M).card=2*M.card := by
  have hd:Disjoint M (M.image nxt):=by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    exact hM j hj hi
  unfold cover
  rw [card_union_of_disjoint hd,card_image_of_injective _ (nxt (n:=N)).injective]
  omega
def ind {N:ℕ} (M:Finset (Fin N)) (i:Fin N) : ℝ := if i∈M then 1 else 0
lemma ind_cover {N:ℕ} {M:Finset (Fin N)} (hM:Match M) (i:Fin N) :
    ind (cover M) i=ind M i+ind M (prv i) := by
  by_cases hi:i∈M
  · have hp:=match_prev hM hi
    simp [ind,mem_cover,hi,hp]
  · by_cases hp:prv i∈M <;> simp [ind,mem_cover,hi,hp]
lemma cover_injective {n:ℕ} (hn:Even n) {A B:Finset (Fin (n+1))}
    (hA:Match A) (hB:Match B) (he:cover A=cover B) : A=B := by
  let f:=fun i=>ind A i-ind B i
  have h:∀ i,f i= -f (prv i):=by
    intro i
    have ha:=ind_cover hA i
    have hb:=ind_cover hB i
    rw [he] at ha
    dsimp [f]
    linarith
  have hzero:=alternating_zero hn f h
  ext i
  have hi:=hzero i
  dsimp [f] at hi
  by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp_all [ind]
noncomputable def coverEquiv {n:ℕ} (hn:Even n) : Matching (n+1)≃PerfectSets (n+1) :=
  Equiv.ofBijective (fun M=>⟨cover M.1,⟨M.1,M.2,rfl⟩⟩) (by
    constructor
    · intro A B h
      apply Subtype.ext
      exact cover_injective hn A.2 B.2 (congrArg Subtype.val h)
    · intro S
      obtain ⟨M,hM,he⟩:=S.2
      exact ⟨⟨M,hM⟩,Subtype.ext he⟩)
noncomputable def perfectCountFormula (N t:ℕ) :=
  ∑ S:PerfectSets N,(t+N-S.1.card/2).choose N
lemma matchingCount_perfect {n:ℕ} (hn:Even n) (t:ℕ) :
    matchingCountFormula (n+1) t=perfectCountFormula (n+1) t := by
  unfold matchingCountFormula perfectCountFormula
  have h:∀ M:Matching (n+1),
    (t+(n+1)-M.1.card).choose (n+1) =
    (t+(n+1)-(coverEquiv hn M).1.card/2).choose (n+1):=by
    intro M
    change (t+(n+1)-M.1.card).choose (n+1)=
      (t+(n+1)-(cover M.1).card/2).choose (n+1)
    rw [cover_card M.2]
    congr 1
    omega
  calc
    _ = ∑ M:Matching (n+1),(t+(n+1)-(coverEquiv hn M).1.card/2).choose (n+1) :=
      sum_congr rfl (fun M _=>h M)
    _ = _ := (coverEquiv hn).sum_comp (fun S:PerfectSets (n+1)=>(t+(n+1)-S.1.card/2).choose (n+1))
theorem odd_ehrhart_formula {n:ℕ} (hn:Even n) (t:ℕ) :
    latticeCount (n+1) t=perfectCountFormula (n+1) t+(t+(n+1)-(n/2+1)).choose (n+1) := by
  rw [lattice_count_odd hn,matchingCount_perfect hn]
#print axioms odd_ehrhart_formula
end DK
