module
public import Dominance
public import CandidateCount
public import SmallAffine
@[expose] public section
namespace PlaneDeg
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

/-- The four prescribed families are exactly the maximal proper weak degenerations
of every finite projective plane and every finite affine plane with lines of size
at least three. The number counts labelled matroids, not isomorphism classes. -/
theorem liwski_mohammadi_prebet_conjecture_7_5
    (G : Plane P L) (inf : Option L) (hv : G.valid inf) :
    (∃ M : Matroid P, G.orig inf M) ∧
    (∀ t : Tag P L, G.tagValid inf t → ∃ N : Matroid P, G.isTag inf t N) ∧
    ∀ M : Matroid P, G.orig inf M →
      (∀ N : Matroid P, maxBelow M N ↔ G.candidate inf N) ∧
      Nat.card {N : Matroid P // maxBelow M N} =
        if inf.isSome then 3*G.q^2+G.q+1 else 3*(G.q^2+G.q+1)+1 := by
  refine ⟨G.orig_exists inf hv,fun t ht => G.tag_exists inf hv t ht,fun M hM => ?_⟩
  have hclass : ∀ N : Matroid P, maxBelow M N ↔ G.candidate inf N :=
    fun _ => G.maximal_iff_candidate hv hM
  refine ⟨hclass,?_⟩
  rw [G.valid_degenerations_card hv hclass, G.visible_card, G.active_line_count]
  cases inf <;> simp <;> omega

/-- Exact classification of the order-two affine geometry, if the term
"affine plane" is interpreted literally to include lines of size two. -/
theorem liwski_mohammadi_prebet_affine_order_two
    (G : Plane P L) (i : L) (hq : G.q=2) :
    (∃ M : Matroid P, G.orig (some i) M) ∧
    ∀ M : Matroid P, G.orig (some i) M →
      (∀ N : Matroid P, maxBelow M N ↔
        ∃ x∈G.visible (some i), G.isTag (some i) (.coloop x) N) ∧
      Nat.card {N : Matroid P // maxBelow M N}=4 := by
  refine ⟨G.orig_exists_all (some i),fun M hM => ?_⟩
  exact ⟨fun _ => G.affine_two_classification i hq hM,G.affine_two_degenerations_card i hq hM⟩

#print axioms liwski_mohammadi_prebet_conjecture_7_5
#print axioms liwski_mohammadi_prebet_affine_order_two
end PlaneDeg
