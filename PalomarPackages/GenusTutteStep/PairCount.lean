module
public import CoreBasics
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

abbrev CorePairs (M:Matroid E)(C:Finset E) :=
  {p:E×E // p.1∈C ∧ p.2∈C ∧ classOf M p.1≠classOf M p.2}

lemma pair_extension (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B)(p:CorePairs M C):
    ∃ F:Finset E,M.IsBase (F:Set E)∧F \ B={p.val.1,p.val.2} := by
  have ha:=mem_sdiff.mp (hC p.property.1)
  have hb:=mem_sdiff.mp (hC p.property.2.1)
  have hi: M.Indep {p.val.1,p.val.2}:=(core_pair_indep_iff ha.1 hb.1).mpr p.property.2.2 |>.1
  apply diff_base_cover M B hB {p.val.1,p.val.2}
  · simpa using hi
  · simp [ha.2,hb.2]

def pairImage (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B)(p:CorePairs M C):
    {F:Finset E // M.IsBase (F:Set E)} × Bool :=
  (⟨Classical.choose (pair_extension M B C hB hC p),(Classical.choose_spec (pair_extension M B C hB hC p)).1⟩,
    decide ((Fintype.equivFin E) p.val.1 < (Fintype.equivFin E) p.val.2))

lemma pairImage_spec (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B)(p:CorePairs M C):
    (pairImage M B C hB hC p).1.val \ B={p.val.1,p.val.2} :=
  (Classical.choose_spec (pair_extension M B C hB hC p)).2

lemma pairImage_injective (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B):Function.Injective (pairImage M B C hB hC) := by
  intro a b h
  have hsets:({a.val.1,a.val.2}:Finset E)={b.val.1,b.val.2}:=by
    rw [←pairImage_spec M B C hB hC a,←pairImage_spec M B C hB hC b,h]
  have hb:=congrArg Prod.snd h
  change decide ((Fintype.equivFin E) a.val.1 < (Fintype.equivFin E) a.val.2)=
    decide ((Fintype.equivFin E) b.val.1 < (Fintype.equivFin E) b.val.2) at hb
  have hna:a.val.1≠a.val.2:=fun he=>a.property.2.2 (congrArg (classOf M) he)
  have hnb:b.val.1≠b.val.2:=fun he=>b.property.2.2 (congrArg (classOf M) he)
  have h₁:a.val.1∈({b.val.1,b.val.2}:Finset E):=by rw [←hsets];simp
  have h₂:a.val.2∈({b.val.1,b.val.2}:Finset E):=by rw [←hsets];simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  apply Subtype.ext
  apply Prod.ext
  all_goals
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact False.elim (hna (h₁.trans h₂.symm))
    · assumption
    · exfalso
      rw [h₁,h₂] at hb
      have hn:(Fintype.equivFin E) b.val.1 ≠ (Fintype.equivFin E) b.val.2:=
        fun he=>hnb ((Fintype.equivFin E).injective he)
      rcases lt_or_gt_of_ne hn with hc|hc
      · simp [hc,not_lt_of_ge hc.le] at hb
      · simp [hc,not_lt_of_ge hc.le] at hb
    · exact False.elim (hna (h₁.trans h₂.symm))

theorem pair_count_bound (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B): Nat.card (CorePairs M C)≤2*baseCount M := by
  have h:=Nat.card_le_card_of_injective _ (pairImage_injective M B C hB hC)
  rw [Nat.card_prod] at h
  simpa [baseCount,Nat.mul_comm] using h

def classesRep (M:Matroid E)(C:Finset E)(A:↥(C.image (classOf M))):E :=
  Classical.choose (mem_image.mp A.property)

lemma classesRep_mem (M:Matroid E)(C:Finset E)(A:↥(C.image (classOf M))):
    classesRep M C A∈C := (Classical.choose_spec (mem_image.mp A.property)).1
lemma classesRep_spec (M:Matroid E)(C:Finset E)(A:↥(C.image (classOf M))):
    classOf M (classesRep M C A)=A.val := (Classical.choose_spec (mem_image.mp A.property)).2

lemma classesRep_injective (M:Matroid E)(C:Finset E):
    Function.Injective (classesRep M C) := by
  intro a b h
  exact Subtype.ext ((classesRep_spec M C a).symm.trans (congrArg (classOf M) h |>.trans (classesRep_spec M C b)))

def repPairMap (M:Matroid E)(C:Finset E)(p:↥((C.image (classOf M)).offDiag)):CorePairs M C :=
  let a:↥(C.image (classOf M)):=⟨p.val.1,(mem_offDiag.mp p.property).1⟩
  let b:↥(C.image (classOf M)):=⟨p.val.2,(mem_offDiag.mp p.property).2.1⟩
  ⟨(classesRep M C a,classesRep M C b),classesRep_mem M C a,classesRep_mem M C b,by
    rw [classesRep_spec,classesRep_spec]
    exact (mem_offDiag.mp p.property).2.2⟩

lemma repPairMap_injective (M:Matroid E)(C:Finset E):
    Function.Injective (repPairMap M C) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val ((classesRep_injective M C) (congrArg (fun x:CorePairs M C=>x.val.1) h))
  · exact congrArg Subtype.val ((classesRep_injective M C) (congrArg (fun x:CorePairs M C=>x.val.2) h))

theorem class_pair_bound (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))(hC:C⊆outsideCore M B):
    ((C.image (classOf M)).card)^2 ≤ 4*baseCount M := by
  have hb:=baseCount_pos M
  have h:=Nat.card_le_card_of_injective _ (repPairMap_injective M C)
  have h' := h.trans (pair_count_bound M B C hB hC)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,offDiag_card] at h'
  let d:=(C.image (classOf M)).card
  change d*d-d≤2*baseCount M at h'
  change d^2≤4*baseCount M
  rw [pow_two]
  by_cases hd:d≤1
  · have hh:d*d≤1*1:=Nat.mul_le_mul hd hd
    omega
  · have hh:2*d≤d*d:=Nat.mul_le_mul_right d (by omega)
    omega

#print axioms class_pair_bound
end
end GenusTutteStep
