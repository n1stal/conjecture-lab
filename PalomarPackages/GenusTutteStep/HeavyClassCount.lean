module
public import HeavyExchange
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

theorem heavy_choice (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B){e0 a b e:E}(he0:e0∈C)(ha:a∈exchangeSupport M B e0)
    (hb:b∈basisCore M B)(he:e∈classSlice M C e0):
    ∃ F:Finset E,M.IsBase (F:Set E)∧F∩classSlice M C e0={e} ∧
      B\F=(if b∈exchangeSupport M B e0 then {b} else {a,b}) := by
  let P:=classSlice M C e0
  let S:=exchangeSupport M B e0
  have heC:e∈C:=(mem_classSlice.mp he).1
  have heCore:e∈coreElements M:=(mem_sdiff.mp (hC heC)).1
  have heB:e∉B:=(mem_sdiff.mp (hC heC)).2
  have he0Core:e0∈coreElements M:=(mem_sdiff.mp (hC he0)).1
  have hS:S=exchangeSupport M B e:=class_support_eq M B he0Core heCore (mem_classSlice.mp he).2
  have hbB:b∈B:=(mem_inter.mp hb).1
  have haB:a∈B:=(mem_exchangeSupport.mp ha).1
  have hPnotB(x:E)(hx:x∈P):x∉B:=(mem_sdiff.mp (hC (mem_classSlice.mp hx).1)).2
  by_cases hbS:b∈S
  · have hbase:=support_swap M B hB (mem_coreElements.mp heCore).1 (hS ▸ hbS)
    refine ⟨insert e (B.erase b),hbase,?_,?_⟩
    · change insert e (B.erase b)∩P={e}
      ext x
      simp only [mem_inter,mem_insert,mem_erase,mem_singleton]
      constructor
      · rintro ⟨h,hxP⟩
        exact h.elim id (fun hx=>False.elim (hPnotB x hxP hx.2))
      · rintro rfl
        exact ⟨Or.inl rfl,he⟩
    · change B\insert e (B.erase b)=(if b∈S then {b} else {a,b})
      rw [ite_eq_left hbS]
      ext x
      simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
      constructor
      · rintro ⟨hx,hn⟩
        by_contra h
        exact hn (Or.inr ⟨h,hx⟩)
      · rintro rfl
        exact ⟨hbB,fun h=>h.elim (fun heq=>heB (heq ▸ hbB)) (fun h=>h.1 rfl)⟩
  · obtain ⟨f,hfB,hF⟩:=off_exchange M B hB hb
    have hfP:f∉P:=by
      intro hf
      have hfCore:f∈coreElements M:=(mem_sdiff.mp (hC (mem_classSlice.mp hf).1)).1
      have hsf:S=exchangeSupport M B f:=class_support_eq M B he0Core hfCore (mem_classSlice.mp hf).2
      have hbF: b∈exchangeSupport M B f:=mem_exchangeSupport.mpr ⟨hbB,
        (exchange_iff_not_closure M B hB hfB hbB (mem_coreElements.mp hfCore).1.mem_ground).mp hF⟩
      exact hbS (hsf ▸ hbF)
    have ha':a∈exchangeSupport M B e:=by rw [←hS]; exact ha
    have hbase:=double_exchange M B hB ha' hbB (hS ▸ hbS) heB (mem_coreElements.mp heCore).1 hfB hF
    refine ⟨insert f (insert e ((B.erase b).erase a)),hbase,?_,?_⟩
    · change insert f (insert e ((B.erase b).erase a))∩P={e}
      ext x
      simp only [mem_inter,mem_insert,mem_erase,mem_singleton]
      constructor
      · rintro ⟨h,hxP⟩
        rcases h with rfl|rfl|hx
        · exact False.elim (hfP hxP)
        · rfl
        · exact False.elim (hPnotB x hxP hx.2.2)
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl),he⟩
    · change B\insert f (insert e ((B.erase b).erase a))=(if b∈S then {b} else {a,b})
      rw [ite_eq_right hbS]
      ext x
      simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
      constructor
      · rintro ⟨hx,hn⟩
        by_contra h
        have hh: x≠a∧x≠b:=not_or.mp h
        exact hn (Or.inr (Or.inr ⟨hh.1,hh.2,hx⟩))
      · intro hx
        have hxB:x∈B:=hx.elim (fun h=>h.symm ▸ haB) (fun h=>h.symm ▸ hbB)
        refine ⟨hxB,?_⟩
        rintro (rfl|rfl|ha')
        · exact hfB hxB
        · exact heB hxB
        · exact hx.elim ha'.1 ha'.2.1

def heavyMap (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B){e0 a:E}(he0:e0∈C)(ha:a∈exchangeSupport M B e0)
    (p:↥(basisCore M B) × ↥(classSlice M C e0)) : {F:Finset E//M.IsBase (F:Set E)} :=
  ⟨Classical.choose (heavy_choice M B C hB hC he0 ha p.1.property p.2.property),
   (Classical.choose_spec (heavy_choice M B C hB hC he0 ha p.1.property p.2.property)).1⟩

lemma heavyMap_spec (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B){e0 a:E}(he0:e0∈C)(ha:a∈exchangeSupport M B e0)
    (p:↥(basisCore M B) × ↥(classSlice M C e0)):
    (heavyMap M B C hB hC he0 ha p).val∩classSlice M C e0={p.2.val} ∧
      B\(heavyMap M B C hB hC he0 ha p).val=
        (if p.1.val∈exchangeSupport M B e0 then {p.1.val} else {a,p.1.val}) :=
  (Classical.choose_spec (heavy_choice M B C hB hC he0 ha p.1.property p.2.property)).2

lemma removed_inj (S:Finset E){a:E}(ha:a∈S):
    Function.Injective (fun b:E=>if b∈S then ({b}:Finset E) else {a,b}) := by
  intro b c h
  change (if b∈S then ({b}:Finset E) else {a,b})=(if c∈S then {c} else {a,c}) at h
  by_cases hb:b∈S <;> by_cases hc:c∈S
  · simpa [hb,hc] using h
  · rw [ite_eq_left hb,ite_eq_right hc] at h
    have hmem:c∈({b}:Finset E):=by rw [h];simp
    have hbc:c=b:=mem_singleton.mp hmem
    exact False.elim (hc (hbc.symm ▸ hb))
  · rw [ite_eq_right hb,ite_eq_left hc] at h
    have hmem:b∈({c}:Finset E):=by rw [←h];simp
    have hbc:b=c:=mem_singleton.mp hmem
    exact False.elim (hb (hbc.symm ▸ hc))
  · rw [ite_eq_right hb,ite_eq_right hc] at h
    have hmem:b∈({a,c}:Finset E):=by rw [←h];simp
    rcases mem_insert.mp hmem with hba|hbc
    · exact False.elim (hb (hba.symm ▸ ha))
    · exact mem_singleton.mp hbc

lemma heavyMap_injective (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B){e0 a:E}(he0:e0∈C)(ha:a∈exchangeSupport M B e0):
    Function.Injective (heavyMap M B C hB hC he0 ha) := by
  intro p q h
  have hp:=heavyMap_spec M B C hB hC he0 ha p
  have hq:=heavyMap_spec M B C hB hC he0 ha q
  rw [h] at hp
  apply Prod.ext
  · apply Subtype.ext
    exact removed_inj (exchangeSupport M B e0) ha (hp.2.symm.trans hq.2)
  · apply Subtype.ext
    exact singleton_inj.mp (hp.1.symm.trans hq.1)

theorem heavy_class_bound (M:Matroid E)(B C:Finset E)(hB:M.IsBase (B:Set E))
    (hC:C⊆outsideCore M B){e0:E}(he0:e0∈C):
    (basisCore M B).card*(classSlice M C e0).card≤baseCount M := by
  have h0:=mem_sdiff.mp (hC he0)
  obtain ⟨a,ha⟩:=support_nonempty M B hB h0.2 (mem_coreElements.mp h0.1).1
  have hh:=Nat.card_le_card_of_injective _ (heavyMap_injective M B C hB hC he0 ha)
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe] at hh
  exact hh

#print axioms heavy_class_bound
end
end GenusTutteStep
