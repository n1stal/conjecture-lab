module
public import MatrixTheorem
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Determinant
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- The usual vector representation of an actual finite matroid:
    the independent sets are exactly the linearly independent indexed vectors. -/
def MatrixRepresents (M : Matroid E) (v : E→Fin r→K) : Prop :=
  M.E=Set.univ ∧ ∀ X:Set E, M.Indep X ↔ LinearIndepOn K v X

/-- Rank of every subset agrees with the dimension of its represented span. -/
theorem rank_eq_span (M : Matroid E) (v : E→Fin r→K) (h : MatrixRepresents M v)
    (X : Set E) : (M.eRk X).toNat = finrank K (span K (v '' X)) := by
  classical
  obtain ⟨B,hB⟩ := M.exists_isBasis' X
  have hi := (h.2 B).mp hB.indep
  have hspan : span K (v '' B) = span K (v '' X) := by
    apply le_antisymm (span_mono (image_mono hB.subset))
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hdep
    have hne : e∉B := fun hmem => hdep (subset_span ⟨e,hmem,rfl⟩)
    have hins := hi.insert hdep
    exact hB.insert_not_indep ⟨he,hne⟩ ((h.2 (insert e B)).mpr hins)
  let : Fintype B := Fintype.ofFinite B
  have hli : LinearIndependent K (fun e:B=>v e) := hi.linearIndependent_restrict
  have hdim := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hb : Set.range (fun e:B => v e) = v '' B := by aesop
  rw [Set.finrank,hb,hspan] at hdim
  have hr := hB.encard_eq_eRk
  rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card] at hr
  have hh := congrArg ENat.toNat hr
  simp only [ENat.toNat_natCast] at hh
  exact hh.symm.trans hdim

theorem matroid_rank (M : Matroid E) (v : E→Fin r→K) (h : MatrixRepresents M v)
    (hV : span K (range v)=⊤) : M.eRank.toNat = r := by
  have H := rank_eq_span M v h M.E
  rw [Matroid.eRk_ground,h.1,image_univ,hV,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at H
  exact H

def matroidBaseSums (M : Matroid E) (w:E→G) : Finset G := by
  classical
  exact Finset.univ.filter (fun s=> ∃ B : Finset E, M.IsBase (B:Set E) ∧ ∑ e∈B,w e=s)

theorem mem_matroidBaseSums (M:Matroid E) (w:E→G) (s:G) :
    s∈matroidBaseSums M w ↔ ∃ B:Finset E, M.IsBase (B:Set E) ∧ ∑ e∈B,w e=s := by
  classical simp [matroidBaseSums]

/-- Matrix determinants and the actual matroid bases give identical base-weight sets. -/
theorem matroidBaseSums_eq (M : Matroid E) (v : E→Fin r→K) (h:MatrixRepresents M v)
    (hV:span K (range v)=⊤) (w:E→G) :
    matroidBaseSums M w = matrixBaseSums v w := by
  classical
  have hrank : M.eRank = (r:ℕ∞) := by
    obtain ⟨B,hB⟩ := M.exists_isBase
    have he := hB.encard_eq_eRank
    have hf := (Set.toFinite B).encard_eq_coe
    rw [he] at hf
    rw [hf,matroid_rank M v h hV]
  ext s
  rw [mem_matroidBaseSums,mem_matrixBaseSums]
  constructor
  · rintro ⟨B,hB,hs⟩
    have hc : B.card=r := by
      have he := hB.encard_eq_eRank
      rw [Set.encard_coe_eq_coe_finsetCard,hrank] at he
      exact ENat.natCast_inj.mp he
    let e : Fin r ≃ (↑B:Set E) := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
    let f : Fin r→E := fun j=> e j
    have hli : LinearIndependent K (fun j=>v (f j)) := by
      have hi : LinearIndependent K (fun j:(↑B:Set E)=>v j) := ((h.2 _).mp hB.indep).linearIndependent_restrict
      exact hi.comp e e.injective
    let b := basisOfLinearIndependentOfCardEqFinrank' (fun j => v (f j)) hli (by simp)
    have hb : ⇑b = (fun j => v (f j)) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    refine ⟨f,?_,?_⟩
    · have H := (Pi.basisFun K (Fin r)).isUnit_det b
      rw [show (Pi.basisFun K (Fin r)).det b = (Matrix.of (fun j => v (f j))).det by
        rw [hb,Pi.basisFun_det_apply]] at H
      exact H.ne_zero
    · rw [←hs]
      calc
        ∑ j, w (f j) = ∑ j:(↑B:Set E),w j := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ j∈B,w j := by simp [Finset.sum_attach]
  · rintro ⟨f,hf,hs⟩
    have hli : LinearIndependent K (fun j=>v (f j)) := Matrix.linearIndependent_rows_of_det_ne_zero hf
    have hinj : Function.Injective f := fun a b he => hli.injective (congrArg v he)
    let B := Finset.univ.image f
    have hb : (↑B:Set E) = range f := by ext; simp [B]
    have hBcount : B.card=r := by simp [B,Finset.card_image_of_injective _ hinj]
    have hLI : LinearIndepOn K v (↑B:Set E) := by
      rw [hb]
      let e := Equiv.ofInjective f hinj
      have hi : LinearIndependent K ((fun j:range f => v j) ∘ e) := hli
      exact (linearIndependent_equiv e).mp hi
    have hI := (h.2 _).mpr hLI
    have hB : M.IsBase (↑B:Set E) := hI.isBase_of_eRk_ge (Set.toFinite _) (by
      rw [hI.eRk_eq_encard,hrank,Set.encard_coe_eq_coe_finsetCard,hBcount])
    refine ⟨B,hB,?_⟩
    rw [←hs]
    exact Finset.sum_image (fun a _ b _ he => hinj he)

end DeterminantalKneser
