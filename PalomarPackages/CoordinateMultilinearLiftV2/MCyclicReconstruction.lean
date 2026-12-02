module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Data.Set.Card
@[expose] public section
namespace FulcherCoord
open Matroid Set Classical
noncomputable section
variable {E:Type*} [hE:Finite E]

def MCyclic (M:Matroid E) (S:Set E) : Prop :=
    ∀ e∈S,∃ C⊆S,M.IsCircuit C ∧ e∈C

def MCyclicFlat (M:Matroid E) (S:Set E) : Prop :=
    M.IsFlat S ∧ MCyclic M S

abbrev mrank (M:Matroid E) (S:Set E) : ℕ := (M.eRk S).toNat

theorem mrank_mono (M:Matroid E) : Monotone (mrank M) :=
  fun _ B h => ENat.toNat_le_toNat (M.eRk_mono h) (M.isRkFinite_set B).eRk_lt_top.ne

theorem mrank_bound (M:Matroid E) (S:Set E) : mrank M S≤S.ncard :=
  ENat.toNat_le_toNat (M.eRk_le_encard S) (Set.toFinite S).encard_lt_top.ne

theorem mrank_le_card_gap (M:Matroid E) (S T:Set E) :
    mrank M S ≤ mrank M T+(S.ncard-(S∩T).ncard) := by
  have h:=ENat.toNat_le_toNat (M.eRk_le_eRk_inter_add_eRk_sdiff S T)
      (ENat.add_lt_top.mpr ⟨(M.isRkFinite_set (S∩T)).eRk_lt_top,(M.isRkFinite_set (S\T)).eRk_lt_top⟩).ne
  rw [ENat.toNat_add (M.isRkFinite_set (S∩T)).eRk_lt_top.ne (M.isRkFinite_set (S\T)).eRk_lt_top.ne] at h
  have h2:=mrank_mono M (show S∩T⊆T from inter_subset_right)
  have h3:=mrank_bound M (S\T)
  have h4:=Set.ncard_inter_add_ncard_sdiff_eq_ncard S T
  unfold mrank at *
  omega

theorem mcyclic_iff_rank_delete (M:Matroid E) (hM:M.E=Set.univ) (S:Set E) :
    MCyclic M S ↔ ∀e∈S,mrank M (S\{e})=mrank M S := by
  constructor
  · intro hc e he
    obtain ⟨C,hCS,hC,heC⟩:=hc e he
    have hecl:=hC.mem_closure_sdiff_singleton_of_mem heC
    have hx:=M.closure_subset_closure (sdiff_subset_sdiff_left hCS) hecl
    have hsub:S⊆M.closure (S\{e}) := by
      intro x hxS
      by_cases heq:x=e
      · simpa [heq] using hx
      · exact M.mem_closure_of_mem' ⟨hxS,by simpa using heq⟩ (by rw [hM];trivial)
    have hm1:=M.eRk_mono hsub
    rw [M.eRk_closure_eq] at hm1
    exact le_antisymm (mrank_mono M sdiff_subset)
      (ENat.toNat_le_toNat hm1 (M.isRkFinite_set (S\{e})).eRk_lt_top.ne)
  · intro hr e he
    by_contra h
    have hn:e∉M.closure (S\{e}) := by
      intro hc
      obtain ⟨C,hC,hcirc,heC⟩:=M.exists_isCircuit_of_mem_closure hc (by simp)
      apply h
      refine ⟨C,hC.trans ?_,hcirc,heC⟩
      exact insert_subset he sdiff_subset
    have hRank:=M.eRk_insert_eq_add_one (X:=S\{e}) (e:=e) ⟨by rw [hM];trivial,hn⟩
    have hi : insert e (S\{e})=S := by
      ext x
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
      by_cases hx:x=e <;> simp_all
    rw [hi] at hRank
    have hh:=congrArg ENat.toNat hRank
    rw [ENat.toNat_add (M.isRkFinite_set (S\{e})).eRk_lt_top.ne (by simp)] at hh
    have hSame:=hr e he
    unfold mrank at *
    simp only [ENat.toNat_one] at hh
    omega

theorem exists_mcyclic_equal_nullity (M:Matroid E) (hM:M.E=Set.univ) (S:Set E) :
    ∃ C⊆S,MCyclic M C ∧ C.ncard-mrank M C=S.ncard-mrank M S := by
  let P : ℕ→Prop:=fun n=>∃C⊆S,C.ncard-mrank M C=S.ncard-mrank M S ∧ C.ncard=n
  have hP:∃n,P n:=⟨S.ncard,S,Subset.rfl,rfl,rfl⟩
  obtain ⟨C,hCS,hNull,hCard⟩:=Nat.find_spec hP
  refine ⟨C,hCS,(mcyclic_iff_rank_delete M hM C).mpr ?_,hNull⟩
  intro e he
  have hle:=mrank_mono M (show C\{e}⊆C from sdiff_subset)
  have hgap:=mrank_le_card_gap M C (C\{e})
  rw [inter_eq_right.mpr sdiff_subset,Set.ncard_sdiff_singleton_of_mem he] at hgap
  by_contra hn
  have hd:=Set.ncard_sdiff_singleton_of_mem he
  have hpos:=(Set.ncard_pos (Set.toFinite C)).mpr ⟨e,he⟩
  have hbr:=mrank_bound M (C\{e})
  have hcr:=mrank_bound M C
  have hnew:(C\{e}).ncard-mrank M (C\{e})=S.ncard-mrank M S := by omega
  have hmin:=Nat.find_min' hP (show P (C\{e}).ncard from ⟨C\{e},sdiff_subset.trans hCS,hnew,rfl⟩)
  omega

omit hE in theorem mcyclic_closure (M:Matroid E) (hM:M.E=Set.univ) {S:Set E} (h:MCyclic M S) :
    MCyclicFlat M (M.closure S) := by
  refine ⟨M.isFlat_closure S,?_⟩
  intro e he
  by_cases heS:e∈S
  · obtain ⟨C,hCS,hC,heC⟩:=h e heS
    refine ⟨C,hCS.trans ?_,hC,heC⟩
    exact M.subset_closure S (by rw [hM]; exact subset_univ _)
  · obtain ⟨C,hCs,hC,heC⟩:=M.exists_isCircuit_of_mem_closure he heS
    refine ⟨C,hCs.trans (insert_subset he ?_),hC,heC⟩
    exact M.subset_closure S (by rw [hM];exact subset_univ _)

theorem matroid_cyclic_reconstruction (M:Matroid E) (hM:M.E=Set.univ) (S:Set E) :
    (∃ Z,MCyclicFlat M Z ∧ mrank M S=mrank M Z+(S.ncard-(S∩Z).ncard)) ∧
      ∀ Z,mrank M S≤mrank M Z+(S.ncard-(S∩Z).ncard) := by
  refine ⟨?_,mrank_le_card_gap M S⟩
  obtain ⟨C,hCS,hC,hNull⟩:=exists_mcyclic_equal_nullity M hM S
  let Z:=M.closure C
  refine ⟨Z,mcyclic_closure M hM hC,?_⟩
  have hR:mrank M Z=mrank M C:=by simp [Z,mrank,M.eRk_closure_eq]
  have hCZ:C⊆Z:=M.subset_closure C (by rw [hM];exact subset_univ _)
  have hcard:=Set.ncard_mono (subset_inter hCS hCZ)
  have hgap:=mrank_le_card_gap M S Z
  have hbc:=mrank_bound M C
  have hbs:=mrank_bound M S
  have hcard2:=Set.ncard_mono (show S∩Z⊆S from inter_subset_left)
  omega
#print axioms matroid_cyclic_reconstruction
end
end FulcherCoord
