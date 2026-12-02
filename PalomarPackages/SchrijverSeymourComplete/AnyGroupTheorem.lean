module
public import GroupTransfer
@[expose] public section
namespace DeterminantalKneser
open Set Finset Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
variable {E G:Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

def labelMap (w:E→G):(E→ℤ)→ₗ[ℤ] G:=
  ∑ e:E,(LinearMap.proj e).smulRight (w e)

lemma label_mem_range (w:E→G)(e:E):w e∈(labelMap w).range:=by
  refine ⟨Pi.single e 1,?_⟩
  unfold labelMap
  simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ h;simp [Pi.single_eq_of_ne h]
  · simp

def liftedWeight (w:E→G):E→(labelMap w).range:=
  fun e=>⟨w e,label_mem_range w e⟩

lemma label_range_surj (w:E→G):Function.Surjective (labelMap w).rangeRestrict:=by
  rintro ⟨g,⟨x,hx⟩⟩
  exact ⟨x,Subtype.ext hx⟩

variable {K:Type*} [Field K] [IsAlgClosed K] [Infinite K] [CharZero K] {r:ℕ}

/-- Schrijver–Seymour for every finite characteristic-zero represented matroid
and every abelian weight group, without any finiteness condition on the group. -/
theorem schrijver_seymour_any_group_algclosed
    (M:Matroid E)(v:E→Fin r→K)(w:E→G)
    (h:MatrixRepresents M v)(hV:span K (range v)=⊤):
    let S:=anyBaseSums M w
    let H:=weightStab S
    Nat.card H*(1+activeRankSum M w H-M.eRank.toNat)≤S.card:=by
  classical
  let A:=(labelMap w).range
  let vW:=liftedWeight w
  let fA:A→+G:=A.subtype.toAddMonoidHom
  have hA:Function.Injective fA:=Subtype.val_injective
  have h1:=transfer_values M vW fA hA.injOn
  have he:(fA∘vW)=w:=rfl
  rw [he] at h1
  obtain ⟨Q,instQ,instFQ,f,hf⟩:=finite_separation (Pi.basisFun ℤ E)
      ((labelMap w).rangeRestrict) (label_range_surj w)
      (testSet (anyBaseSums M vW) (univ.image vW))
  let := instQ
  let := instFQ
  let : DecidableEq Q:=Classical.decEq Q
  have h2:=transfer_values M vW f hf
  have hcard:(Fintype.card Q:K)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have hb:=schrijver_seymour_algclosed M v (f∘vW) h hV hcard
  dsimp only at hb ⊢
  rw [←anyBaseSums_eq_finite,←activeRankSum_eq_finite] at hb
  rw [h2.1,h2.2.1,h2.2.2] at hb
  rw [h1.1,h1.2.1,h1.2.2]
  exact hb

#print axioms schrijver_seymour_any_group_algclosed
end
end DeterminantalKneser
