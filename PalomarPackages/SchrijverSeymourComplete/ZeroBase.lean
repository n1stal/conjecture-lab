module
public import ZeroMainAux
public import DualRepresentation
public import RadoPartition
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- Exact all-group-order extension of Schrijver–Seymour Theorem 3.1 to
    characteristic-zero representable finite matroids (hence their graph C1.3). -/
theorem zero_base (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    (hmod:∀ A:Finset E,∃ B:Finset E,M.IsBase (B:Set E) ∧ Fintype.card G∣(B∩A).card) :
    ∃ B:Finset E,M.IsBase (B:Set E) ∧ ∑ e∈B,w e=0 := by
  obtain ⟨s,u,hu,huV⟩ := dual_representation M v h hV
  apply (mem_matroidBaseSums M w 0).mp
  apply zero_base_aux M v w h hV u hu huV hmod
  intro a ha hHall
  exact rado_partition M v h hV _ a ha hHall

/-- Source Theorem 3.6 at every group order for representable finite matroids. -/
theorem zero_base_pconnected (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤)
    (hC:MatroidPConnected M (Fintype.card G)) (hdiv:Fintype.card G∣M.eRank.toNat) :
    ∃ B:Finset E,M.IsBase (B:Set E) ∧ ∑ e∈B,w e=0 := by
  exact zero_base M v w h hV (pconnected_count M h.1 _ Fintype.card_pos hC hdiv)

/-- Source graph C1.4 extended to characteristic-zero representable matroids:
    if a nonzero-sum weighting exists, then a binary-valued one exists. -/
theorem zero_base_binary_obstruction (M:Matroid E) (v:E→Fin r→K)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤) (p:ℕ) (hp:0<p)
    (w:E→ZMod p) (hn:∀ B:Finset E,M.IsBase (B:Set E)→∑ e∈B,w e≠0) :
    ∃ w':E→ZMod p,(∀ e,w' e=0∨w' e=1) ∧
      ∀ B:Finset E,M.IsBase (B:Set E)→∑ e∈B,w' e≠0 := by
  classical
  let : NeZero p := ⟨by omega⟩
  have hmod : ¬∀ A:Finset E,∃ B:Finset E,M.IsBase (B:Set E) ∧ p∣(B∩A).card := by
    intro hbad
    obtain ⟨B,hB,hz⟩ := zero_base M v w h hV (by simpa using hbad)
    exact hn B hB hz
  push Not at hmod
  obtain ⟨A,hA⟩:=hmod
  refine ⟨fun e=>if e∈A then 1 else 0,fun e=>by by_cases he:e∈A <;> simp [he],?_⟩
  intro B hB
  rw [binary_sum]
  have hne := hA B hB
  rw [nsmul_eq_mul, mul_one]
  intro hz
  apply hne
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

#print axioms zero_base
#print axioms zero_base_pconnected
#print axioms zero_base_binary_obstruction
end DeterminantalKneser
