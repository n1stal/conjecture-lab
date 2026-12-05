module
public import FSSDiameterMetric

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped BigOperators Classical
variable {α:Type*} [DecidableEq α]

theorem down_lower_mem {F:Finset (Finset α)} {z:α} {A:Finset α} (hz:z∉A) :
    A∈Down.compression z F ↔ A∈F∨insert z A∈F := by
  rw [Down.mem_compression,erase_eq_of_notMem hz]
  tauto

theorem down_upper_mem {F:Finset (Finset α)} {z:α} {A:Finset α}(hz:z∉A) :
    insert z A∈Down.compression z F ↔ insert z A∈F∧A∈F := by
  rw [Down.mem_compression,erase_insert hz,insert_idem]
  tauto

theorem down_upper_both {F:Finset (Finset α)} {z:α} {A:Finset α}
    (hA:A∈Down.compression z F)(hz:z∈A): A∈F∧A.erase z∈F := by
  have he:=down_upper_mem (F:=F) (A:=A.erase z) (notMem_erase z A)
  rw [insert_erase hz] at he
  exact he.mp hA

theorem down_base_preimage {F:Finset (Finset α)} {z:α} {A:Finset α}
    (hA:A∈Down.compression z F) :
    ∃ B∈F,B.erase z=A.erase z := by
  by_cases hz:z∈A
  · exact ⟨A,(down_upper_both hA hz).1,rfl⟩
  · rcases (down_lower_mem hz).mp hA with h|h
    · exact ⟨A,h,rfl⟩
    · exact ⟨insert z A,h,by rw [erase_insert hz,erase_eq_of_notMem hz]⟩

theorem down_supported {S:Finset α} {F:Finset (Finset α)}(hS:Supported S F)(z:α) :
    Supported S (Down.compression z F) := by
  intro A hA
  by_cases hz:z∈A
  · exact hS _ (down_upper_both hA hz).1
  obtain ⟨B,hB,he⟩:=down_base_preimage hA
  rw [erase_eq_of_notMem hz] at he
  rw [←he]
  exact (erase_subset _ _).trans (hS B hB)

theorem down_diameter {s:ℕ} {F:Finset (Finset α)}(hF:SDiameter s F)(z:α) :
    SDiameter s (Down.compression z F) := by
  classical
  intro A hA B hB
  obtain ⟨U,hU,hUA⟩:=down_base_preimage hA
  obtain ⟨V,hV,hVB⟩:=down_base_preimage hB
  by_cases hh:z∈A↔z∈B
  · have h:=hF U hU V hV
    rw [sdist_split z U V,hUA,hVB] at h
    rw [sdist_split z A B,ite_eq_left hh]
    omega
  · have hax : (z∈A∧z∉B)∨(z∉A∧z∈B):=by tauto
    rcases hax with hab|hab
    · obtain ⟨hAf,hAe⟩:=down_upper_both hA hab.1
      rw [sdist_split z A B,ite_eq_right hh]
      by_cases hz:z∈V
      · have h:=hF (A.erase z) hAe V hV
        rw [sdist_split z (A.erase z) V,erase_idem,hVB,ite_eq_right (by
          simp [hz])] at h
        exact h
      · have h:=hF A hAf V hV
        rw [sdist_split z A V,hVB,ite_eq_right (by simp [hab.1,hz])] at h
        exact h
    · obtain ⟨hBf,hBe⟩:=down_upper_both hB hab.2
      rw [sdist_split z A B,ite_eq_right hh]
      by_cases hz:z∈U
      · have h:=hF U hU (B.erase z) hBe
        rw [sdist_split z U (B.erase z),erase_idem,hUA,ite_eq_right (by simp [hz])] at h
        exact h
      · have h:=hF U hU B hBf
        rw [sdist_split z U B,hUA,ite_eq_right (by simp [hab.2,hz])] at h
        exact h

noncomputable def downMap (z:α)(F:Finset (Finset α))(A:Finset α):Finset α:=
  if A.erase z∈F then A else A.erase z

theorem downMap_image (z:α)(F:Finset (Finset α)) :
    F.image (downMap z F)=Down.compression z F := by
  classical
  ext A
  constructor
  · intro hA
    obtain ⟨B,hB,rfl⟩:=mem_image.mp hA
    by_cases h:B.erase z∈F
    · rw [downMap,ite_eq_left h]
      exact Down.mem_compression.mpr (Or.inl ⟨hB,h⟩)
    · rw [downMap,ite_eq_right h]
      exact Down.erase_mem_compression hB
  · intro hA
    rcases Down.mem_compression.mp hA with h|h
    · exact mem_image.mpr ⟨A,h.1,by simp [downMap,h.2]⟩
    · have hz:z∉A:=by
        intro hz
        exact h.1 (insert_eq_of_mem hz ▸ h.2)
      have he:(insert z A).erase z=A:=erase_insert hz
      exact mem_image.mpr ⟨insert z A,h.2,by rw [downMap,he,ite_eq_right h.1]⟩

theorem downMap_inj (z:α)(F:Finset (Finset α)) :
    Set.InjOn (downMap z F) F := by
  classical
  intro A hA B hB he
  by_cases ha:A.erase z∈F <;> by_cases hb:B.erase z∈F
  · simpa [downMap,ha,hb] using he
  · rw [downMap,ite_eq_left ha,downMap,ite_eq_right hb] at he
    exact (hb (he ▸ hA)).elim
  · rw [downMap,ite_eq_right ha,downMap,ite_eq_left hb] at he
    exact (ha (he.symm ▸ hB)).elim
  · rw [downMap,ite_eq_right ha,downMap,ite_eq_right hb] at he
    have hzA:z∈A:=by
      by_contra hz
      exact ha (by simpa [erase_eq_of_notMem hz] using hA)
    have hzB:z∈B:=by
      by_contra hz
      exact hb (by simpa [erase_eq_of_notMem hz] using hB)
    have hh:=congrArg (insert z) he
    simpa [insert_erase hzA,insert_erase hzB] using hh

def weight (F:Finset (Finset α)):ℕ:=∑A∈F,A.card

theorem down_weight_lt {F:Finset (Finset α)} {z:α} {A:Finset α}
    (hA:A∈F)(hAz:A.erase z∉F):
    weight (Down.compression z F)<weight F := by
  classical
  rw [←downMap_image,weight,Finset.sum_image (downMap_inj z F)]
  apply Finset.sum_lt_sum
  · intro B hB
    by_cases hb:B.erase z∈F
    · simp [downMap,hb]
    · simp [downMap,hb,card_le_card (erase_subset z B)]
  · refine ⟨A,hA,?_⟩
    have hz:z∈A:=by
      by_contra hn
      exact hAz (by simpa [erase_eq_of_notMem hn] using hA)
    rw [downMap,ite_eq_right hAz]
    have h:=card_erase_of_mem hz
    have hpos:0<A.card:=card_pos.mpr ⟨z,hz⟩
    omega

def DownStable (S:Finset α)(F:Finset (Finset α)):Prop:=
  ∀A∈F,∀z∈S,A.erase z∈F

theorem downStable_subset {S:Finset α} {F:Finset (Finset α)}
    (hS:Supported S F)(hF:DownStable S F) {A B:Finset α}(hA:A∈F)(hB:B⊆A): B∈F := by
  induction hN:A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases he:A=B
    · exact he ▸ hA
    · have hneq:¬A⊆B:=fun h=>he (Subset.antisymm h hB)
      obtain ⟨z,hzA,hzB⟩:=Finset.not_subset.mp hneq
      have hzS:=hS A hA hzA
      have hA':A.erase z∈F:=hF A hA z hzS
      have hB':B⊆A.erase z:=by
        intro x hx
        exact mem_erase.mpr ⟨fun e=>hzB (e ▸ hx),hB hx⟩
      have hcard:=card_erase_of_mem hzA
      have hpos:0<A.card:=card_pos.mpr ⟨z,hzA⟩
      exact ih (A.erase z).card (by omega) hA' hB' rfl

theorem downStable_union {S:Finset α} {F:Finset (Finset α)} {s:ℕ}
    (hS:Supported S F)(hF:DownStable S F)(hD:SDiameter s F) :
    ∀A∈F,∀B∈F,(A∪B).card≤s := by
  intro A hA B hB
  have hsub:B\A⊆B:=sdiff_subset
  have hB':B\A∈F:=downStable_subset hS hF hB hsub
  have hdis:Disjoint A (B\A):=disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hy).2 hx)
  have he:A∪(B\A)=A∪B:=by ext x; simp only [mem_union,mem_sdiff]; tauto
  have hh:=hD A hA _ hB'
  rw [sdist_disjoint hdis,←card_union_of_disjoint hdis,he] at hh
  exact hh

end FSS1986.DiameterProof
