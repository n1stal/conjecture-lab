module
public import GenusModel
@[expose] public section
namespace GenusTutteStep
open Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false

variable {E:Type*}[Fintype E][DecidableEq E]
variable {h:ℕ}

def spIndep (r:ℕ)(H:Fin h→Finset E)(I:Finset E):Prop :=
  I.card≤ r ∧ ¬ ∃ i,I=H i

theorem sp_not_both_forbidden (r:ℕ)(H:Fin h→Finset E)
    (hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r)
    {A B:Finset E}(hne:A≠B)(hm:r≤(A∩B).card+1) :
    (∃ i,A=H i)→¬ ∃ j,B=H j := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  have hij:i≠j := by
    intro he
    apply hne
    rw [hi,hj,he]
  have hc:=hinter i j hij
  rw [hi,hj] at hm
  omega

theorem sp_empty (r:ℕ)(H:Fin h→Finset E)(hr:0 < r)(hcard:∀ i,(H i).card=r) :
    spIndep r H ∅ := by
  refine ⟨by simp,?_⟩
  rintro ⟨i,hi⟩
  have hc:=hcard i
  rw [←hi,card_empty] at hc
  omega

theorem sp_subset (r:ℕ)(H:Fin h→Finset E)(hcard:∀ i,(H i).card=r)
    {I J:Finset E}(hJ:spIndep r H J)(hIJ:I⊆J):spIndep r H I := by
  refine ⟨(card_le_card hIJ).trans hJ.1,?_⟩
  rintro ⟨i,hi⟩
  have hc:I.card=r := by rw [hi,hcard]
  have hJr:=hJ.1
  have he:I=J := Finset.eq_of_subset_of_card_le hIJ (by omega)
  exact hJ.2 ⟨i,he ▸ hi⟩

theorem sp_augment (r:ℕ)(H:Fin h→Finset E)(hcard:∀ i,(H i).card=r)
    (hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r)
    {I J:Finset E}(_hI:spIndep r H I)(hJ:spIndep r H J)(hIJ:I.card<J.card):
    ∃ x∈J,x∉I ∧ spIndep r H (insert x I) := by
  have hnsub : ¬ J⊆I := fun he=> (not_le_of_gt hIJ) (card_le_card he)
  obtain ⟨x,hxJ,hxI⟩:=Finset.not_subset.mp hnsub
  have hJr:=hJ.1
  have hcx:(insert x I).card=I.card+1:=card_insert_of_notMem hxI
  by_cases hgood:spIndep r H (insert x I)
  · exact ⟨x,hxJ,hxI,hgood⟩
  have hbad:∃ i,insert x I=H i := by
    by_contra hn
    exact hgood ⟨by rw [hcx];omega,hn⟩
  obtain ⟨i,hi⟩:=hbad
  have hrx:I.card+1=r := by rw [←hcx,hi,hcard]
  have hnot:¬ J⊆insert x I := by
    intro hsub
    have he:J=insert x I:=Finset.eq_of_subset_of_card_le hsub (by rw [hcx];omega)
    exact hJ.2 ⟨i,he.trans hi⟩
  obtain ⟨y,hyJ,hyNot⟩:=Finset.not_subset.mp hnot
  have hyI:y∉I := fun hy=>hyNot (mem_insert_of_mem hy)
  have hyx:y≠x := fun he=>hyNot (he ▸ mem_insert_self _ _)
  have hcy:(insert y I).card=I.card+1:=card_insert_of_notMem hyI
  have hne:insert x I≠insert y I := by
    intro he
    have hx: x∈insert y I := he ▸ mem_insert_self _ _
    exact (mem_insert.mp hx).elim (fun hxy=>hyx hxy.symm) hxI
  have hmeet:I⊆insert x I∩insert y I:=by intro z hz; exact mem_inter.mpr ⟨mem_insert_of_mem hz,mem_insert_of_mem hz⟩
  have hm:r≤(insert x I∩insert y I).card+1 := by
    have hc:=card_le_card hmeet
    omega
  refine ⟨y,hyJ,hyI,⟨by omega,?_⟩⟩
  exact sp_not_both_forbidden r H hinter hne hm ⟨i,hi⟩

def sparsePaving (r:ℕ)(H:Fin h→Finset E)(hr:0 < r)
    (hcard:∀ i,(H i).card=r)(hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r):Matroid E :=
  (IndepMatroid.ofFinset Set.univ (spIndep r H) (sp_empty r H hr hcard)
    (fun {_ _}=>sp_subset r H hcard) (fun {_ _}=>sp_augment r H hcard hinter)
    (fun _ _=>Set.subset_univ _)).matroid

theorem sparsePaving_ground (r:ℕ)(H:Fin h→Finset E)(hr:0 < r)
    (hcard:∀ i,(H i).card=r)(hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r):
    (sparsePaving r H hr hcard hinter).E=Set.univ := rfl

theorem sparsePaving_indep (r:ℕ)(H:Fin h→Finset E)(hr:0 < r)
    (hcard:∀ i,(H i).card=r)(hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r)
    (I:Finset E):(sparsePaving r H hr hcard hinter).Indep (I:Set E)↔spIndep r H I := by
  unfold sparsePaving
  rw [IndepMatroid.matroid_indep_iff,IndepMatroid.ofFinset_indep]

/-- Rank equals the common upper bound on all independent subsets if an
independent subset attains the bound. -/
theorem rankN_eq_of_indep_bound (M:Matroid E)(hM:M.E=Set.univ)
    (S:Finset E)(r:ℕ)
    (hupper:∀ I:Finset E,I⊆S→M.Indep (I:Set E)→ I.card≤ r)
    (hlo:∃I:Finset E,I⊆S ∧ M.Indep (I:Set E) ∧ I.card=r):
    rankN M S=r := by
  obtain ⟨I,hI⟩:=M.exists_isBasis (S:Set E) (by rw [hM]; exact Set.subset_univ _)
  let J:=I.toFinite.toFinset
  have hJ:(J:Set E)=I:=Set.Finite.coe_toFinset _
  have hR:rankN M S=J.card:=by
    unfold rankN
    rw [hI.eRk_eq_encard,I.toFinite.encard_eq_coe_toFinset_card,ENat.toNat_natCast]
  have hJS:J⊆S:=Finset.coe_subset.mp (by rw [hJ];exact hI.subset)
  have hJI:M.Indep (J:Set E):=by rw [hJ];exact hI.indep
  obtain ⟨K,hKS,hKI,hK⟩:=hlo
  have hle:=M.eRk_mono (Finset.coe_subset.mpr hKS)
  rw [hKI.eRk_eq_encard] at hle
  have hfinite : M.eRk (S:Set E)≠⊤ := by
    rw [hI.eRk_eq_encard,I.toFinite.encard_eq_coe_toFinset_card];simp
  have hh:=ENat.toNat_le_toNat hle hfinite
  change ((K:Set E).encard).toNat≤ rankN M S at hh
  rw [hR] at hh
  change ((↑K:Set E)).ncard≤J.card at hh
  rw [Set.ncard_coe_finset,hK] at hh
  rw [hR]
  exact le_antisymm (hupper J hJS hJI) hh

theorem sp_small_indep (r:ℕ)(H:Fin h→Finset E)(hcard:∀ i,(H i).card=r)
    (I:Finset E)(hI:I.card < r):spIndep r H I := by
  refine ⟨hI.le,?_⟩
  rintro ⟨i,hi⟩
  have he:I.card=r:=by rw [hi,hcard]
  omega

theorem sp_large_has_basis (r:ℕ)(H:Fin h→Finset E)(hr:0 < r)
    (_hcard:∀ i,(H i).card=r)(hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r)
    (S:Finset E)(hS:r < S.card):∃I:Finset E,I⊆S∧I.card=r∧spIndep r H I := by
  obtain ⟨T,hTS,hTr⟩:=Finset.exists_subset_card_eq hS.le
  by_cases hgood:spIndep r H T
  · exact ⟨T,hTS,hTr,hgood⟩
  have hbad:∃ i,T=H i := by
    by_contra hn
    exact hgood ⟨hTr.le,hn⟩
  have hTne:T.Nonempty:=Finset.card_pos.mp (hTr ▸ hr)
  obtain ⟨x,hx⟩:=hTne
  have hnot:¬ S⊆T := fun he=>(not_le_of_gt hS) (hTr ▸ card_le_card he)
  obtain ⟨y,hyS,hyT⟩:=Finset.not_subset.mp hnot
  let I:=insert y (T.erase x)
  have hIS:I⊆S := by
    dsimp [I]
    exact insert_subset hyS ((erase_subset _ _).trans hTS)
  have hIr:I.card=r := by
    dsimp [I]
    rw [card_insert_of_notMem (fun he=>hyT (mem_of_mem_erase he)),card_erase_of_mem hx,hTr]
    omega
  have hne:T≠I := by
    intro he
    exact hyT (he ▸ (show y∈I from mem_insert_self _ _))
  have hmeet:T.erase x⊆T∩I := by
    intro z hz
    exact mem_inter.mpr ⟨mem_of_mem_erase hz,mem_insert_of_mem hz⟩
  have hm:r≤(T∩I).card+1 := by
    have hc:=card_le_card hmeet
    rw [card_erase_of_mem hx,hTr] at hc
    omega
  refine ⟨I,hIS,hIr,⟨hIr.le,?_⟩⟩
  exact sp_not_both_forbidden r H hinter hne hm hbad

theorem sparsePaving_rank (r:ℕ)(H:Fin h→Finset E)(hr:0 < r)
    (hcard:∀ i,(H i).card=r)(hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r)
    (S:Finset E):
    rankN (sparsePaving r H hr hcard hinter) S=
      (if ∃ i,S=H i then r-1 else min r S.card) := by
  classical
  let M:=sparsePaving r H hr hcard hinter
  have hM:M.E=Set.univ:=rfl
  have hI (I:Finset E) : M.Indep (I:Set E)↔spIndep r H I :=
    sparsePaving_indep r H hr hcard hinter I
  change rankN M S=_
  by_cases hbad:∃ i,S=H i
  · rw [ite_eq_left hbad]
    obtain ⟨i,hi⟩:=hbad
    have hc:S.card=r:=by rw [hi,hcard]
    apply rankN_eq_of_indep_bound M hM
    · intro I hIS hind
      have hh:spIndep r H I:=(hI I).mp hind
      have hle:=hh.1
      by_contra hn
      have hEq:I=S := Finset.eq_of_subset_of_card_le hIS (by rw [hc];omega)
      exact hh.2 ⟨i,hEq.trans hi⟩
    · obtain ⟨I,hIS,hIc⟩:=Finset.exists_subset_card_eq (s:=S) (n:=r-1) (by omega)
      exact ⟨I,hIS,(hI I).mpr (sp_small_indep r H hcard I (by omega)),hIc⟩
  · rw [ite_eq_right hbad]
    apply rankN_eq_of_indep_bound M hM
    · intro I hIS hind
      exact le_min ((hI I).mp hind).1 (card_le_card hIS)
    · by_cases hc:S.card≤ r
      · rw [min_eq_right hc]
        exact ⟨S,Finset.Subset.refl S,(hI S).mpr ⟨hc,hbad⟩,rfl⟩
      · have hs:r < S.card:=by omega
        rw [min_eq_left hs.le]
        obtain ⟨I,hIS,hIr,hi⟩:=sp_large_has_basis r H hr hcard hinter S hs
        exact ⟨I,hIS,(hI I).mpr hi,hIr⟩

theorem sparse_paving_exists (r:ℕ)(H:Fin h→Finset E)(hr:0 < r)
    (hN:r < Fintype.card E)(hcard:∀ i,(H i).card=r)
    (hinter:∀ i j,i≠j→(H i∩H j).card+2≤ r) :
    ∃ M:Matroid E,M.E=Set.univ ∧ M.eRank.toNat=r ∧
      ∀ S:Finset E,rankN M S=(if ∃ i,S=H i then r-1 else min r S.card) := by
  classical
  let M:=sparsePaving r H hr hcard hinter
  have hM : M.E=Set.univ := rfl
  have hrank:=sparsePaving_rank r H hr hcard hinter
  refine ⟨M,hM,?_,hrank⟩
  have hu:=hrank (univ:Finset E)
  have hbad:¬ ∃ i,(univ:Finset E)=H i := by
    rintro ⟨i,he⟩
    have hh:=hcard i
    rw [←he,card_univ] at hh
    omega
  rw [ite_eq_right hbad,card_univ,min_eq_left hN.le] at hu
  simpa [rankN,Matroid.eRk_univ_eq] using hu

#print axioms sparsePaving_indep
#print axioms rankN_eq_of_indep_bound
#print axioms sparse_paving_exists
end
end GenusTutteStep
