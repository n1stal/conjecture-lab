module
public import Dimension
public import CircuitConnected
@[expose] public section
open Finset
namespace FSPrefix
noncomputable section
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

def fullFaceSpec (ha:∀ i,0<a i) (hκ:2≤Fintype.card κ):FaceSpec a where
  T:=univ
  S:=fun _=>univ
  nonempty:=by
    have h:Nonempty κ:=Fintype.card_pos_iff.mp (by omega)
    exact univ_nonempty
  support_nonempty:=by
    intro i
    have h : (univ:Finset κ)≠{i} := by
      intro hh
      have hc:=congrArg Finset.card hh
      simp at hc
      omega
    have h' : (univ:Finset (Fin (a i))).Nonempty:=⟨⟨0,ha i⟩,mem_univ _⟩
    simp [h,h']

omit [DecidableEq κ] in theorem fullFaceSpec_eq (ha:∀ i,0<a i) (hκ:2≤Fintype.card κ):
    FaceOf (fullFaceSpec ha hκ)=Q a := by
  ext x
  simp [FaceOf,fullFaceSpec]

/-- Actual geometric connectedness used in Ferroni--Schröter §1:
the base polytope has dimension one less than the size of the ground set. -/
theorem trunc_full_dimension {M:Matroid (Ground a)} (hM:IsTruncPartition M)
    (ha:∀ i,0<a i) (hκ:2≤Fintype.card κ):
    Module.finrank ℝ (affineSpan ℝ (BasePolytope M)).direction=Fintype.card (Ground a)-1 := by
  rw [Q_eq_basePolytope hM ha (by omega),←fullFaceSpec_eq ha hκ,face_dimension,ground_card]
  simp [fullFaceSpec,hκ]

#print axioms trunc_full_dimension
end
end FSPrefix
