module
public import Iso
public import Join
@[expose] public section
open Finset
namespace BuiltSets
variable {L:Type} [Lattice L] [OrderBot L] [DecidableEq L]
variable {G:Finset L}

/-- Standard nested set complex: every incomparable subfamily of size
at least two has join outside the building set. -/
def Nested (G S:Finset L):Prop :=
  S⊆G ∧ ∀T:Finset L,T⊆S→(∀u∈T,∀v∈T,u≠v→¬u≤v)→2≤T.card→T.sup id∉G

/-- Every clique in the one-skeleton is a simplex. -/
def NestedComplexFlag (G:Finset L):Prop :=
  ∀S:Finset L,S⊆G→(∀u∈S,∀v∈S,u≠v→Nested G {u,v})→Nested G S

theorem nested_pair_iff (u v:L) (hu:u∈G) (hv:v∈G) (hne:u≠v):
    Nested G {u,v} ↔ (u≤v ∨ v≤u ∨ u⊔v∉G) :=by
  constructor
  · intro h
    by_cases huv:u≤v
    · exact Or.inl huv
    by_cases hvu:v≤u
    · exact Or.inr (Or.inl hvu)
    right;right
    have hcard:2≤({u,v}:Finset L).card:=by simp [hne]
    have hanti:∀a∈({u,v}:Finset L),∀b∈({u,v}:Finset L),a≠b→¬a≤b:=by
      intro a ha b hb hab
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (hab rfl).elim
      · exact huv
      · exact hvu
      · exact (hab rfl).elim
    have hmem:=h.2 {u,v} (by rfl) hanti hcard
    simpa [Finset.sup_insert,Finset.sup_singleton] using hmem
  · intro h
    refine ⟨by intro a ha; simp only [mem_insert,mem_singleton] at ha;rcases ha with rfl|rfl <;> assumption,?_⟩
    intro T hT hanti hc
    have hEq:T={u,v}:=eq_of_subset_of_card_le hT (by simpa [hne] using hc)
    subst T
    rcases h with huv|hvu|hjoin
    · exact (hanti u (by simp) v (by simp) hne huv).elim
    · exact (hanti v (by simp) u (by simp) (Ne.symm hne) hvu).elim
    · simpa [Finset.sup_insert,Finset.sup_singleton] using hjoin

theorem flag_iff_nested_complex : Flag G↔NestedComplexFlag G :=by
  constructor
  · intro h S hs hpair
    refine ⟨hs,fun T hT hanti hc hjoin=>?_⟩
    obtain ⟨u,hu,v,hv,hne,hj⟩:=h T (hT.trans hs) hanti hc hjoin
    rcases (nested_pair_iff u v (hs (hT hu)) (hs (hT hv)) hne).mp (hpair u (hT hu) v (hT hv) hne) with huv|hvu|hnj
    · exact hanti u hu v hv hne huv
    · exact hanti v hv u hu (Ne.symm hne) hvu
    · exact hnj hj
  · intro h S hs hanti hc hjoin
    by_contra hb
    have hp:∀u∈S,∀v∈S,u≠v→Nested G {u,v}:=by
      intro u hu v hv hne
      apply (nested_pair_iff u v (hs hu) (hs hv) hne).mpr
      exact Or.inr (Or.inr (fun hj=>hb ⟨u,hu,v,hv,hne,hj⟩))
    exact (h S hs hp).2 S (by rfl) hanti hc hjoin
#print axioms flag_iff_nested_complex
end BuiltSets
