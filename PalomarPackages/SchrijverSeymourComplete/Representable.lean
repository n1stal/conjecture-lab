module
public import MatroidBridge
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [IsAlgClosed K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- Sum of actual matroid ranks of the inverse images of quotient cosets. -/
def cosetRankSum (M : Matroid E) (w:E→G) (H:AddSubgroup G) : ℕ :=
  ∑ q : G⧸H, (M.eRk {e : E | (QuotientAddGroup.mk' H) (w e)=q}).toNat

theorem cosetRankSum_eq (M:Matroid E) (v:E→Fin r→K) (h:MatrixRepresents M v)
    (w:E→G) (H:AddSubgroup G) :
    cosetRankSum M w H =
      ∑ q : G⧸H, finrank K (classSpan v ((QuotientAddGroup.mk' H) ∘ w) q) := by
  unfold cosetRankSum
  apply Finset.sum_congr rfl
  intro q _
  exact rank_eq_span M v h _

/-- Original finite-group Schrijver–Seymour stabilizer formula for actual represented matroids
    over algebraically closed fields with group order nonzero in the field. -/
theorem schrijver_seymour_algclosed (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    (hcard:(Fintype.card G:K)≠0) :
    let S := matroidBaseSums M w
    let H := weightStab S
    Nat.card H * (1 + cosetRankSum M w H - M.eRank.toNat) ≤ S.card := by
  classical
  have hM := schrijver_seymour_matrix r v w hV hcard
  dsimp only at hM ⊢
  have hS := matroidBaseSums_eq M v h hV w
  rw [←hS] at hM
  let H := weightStab (matroidBaseSums M w)
  change Nat.card H * (1 + cosetRankSum M w H - M.eRank.toNat) ≤ (matroidBaseSums M w).card
  rw [Nat.card_eq_fintype_card,cosetRankSum_eq M v h w H,matroid_rank M v h hV]
  exact hM

#print axioms schrijver_seymour_algclosed
end DeterminantalKneser
