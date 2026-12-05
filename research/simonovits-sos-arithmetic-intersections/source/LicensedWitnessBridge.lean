/- Source-only independent adapter draft, NOT COMPILED.
   Mathematical interfaces derived from the Apache-licensed @gdyan2022
   Left to Solve Szabó proof. Actual FC definitions retained. -/
module
public import Szabo272Licensed

@[expose] public section
namespace Erdos272Licensed
open Finset
open scoped Classical

def IsCrooked (S : Finset ℕ) : Prop :=
  ¬ ∃ l : ℕ∞,(S:Set ℕ).IsAPOfLength l

def IsWitnessPair (S : Finset ℕ) (c : ℕ) (Q : Finset ℕ) : Prop :=
  Q.card=2 ∧ Q⊆S.erase c ∧ ¬∃ U : Finset ℕ,
    U⊆S ∧ (∃ l : ℕ∞,(U:Set ℕ).IsAPOfLength l) ∧ insert c Q⊆U

lemma actual_AP_iff_LTS {S : Finset ℕ} (hn : S.Nonempty) :
    (∃ l : ℕ∞,(S:Set ℕ).IsAPOfLength l) ↔ Szabo272.IsAP S := by
  constructor
  · rintro ⟨l,hl⟩
    have hpos : 0<l := by
      by_contra hno
      have hz : l=0 := le_antisymm (le_of_not_gt hno) bot_le
      obtain ⟨x,hx⟩ := hn
      have he := Set.IsAPOfLength.zero.mp (hz ▸ hl)
      have hx' : x∈(S:Set ℕ) := hx
      rw [he] at hx'
      exact hx'
    exact Szabo272.Qn S l hpos hl
  · intro h
    obtain ⟨l,hl,hAP⟩ := Szabo272.Vn h
    exact ⟨l,hAP⟩

lemma crooked_iff_LTS {S : Finset ℕ} (hn : S.Nonempty) :
    IsCrooked S ↔ ¬Szabo272.IsAP S := (actual_AP_iff_LTS hn).not

/-- The licensed prior's selected bad-triple pool is exactly the intrinsic
    AP-cover witness pool required by the new mathematical proof. -/
lemma witness_iff_Qs {S Q : Finset ℕ} {c : ℕ} (hc : c∈S) :
    IsWitnessPair S c Q ↔ Q∈Szabo272.Qs c S := by
  classical
  rw [Szabo272.Wm]
  constructor
  · rintro ⟨hcard,hsub,hbad⟩
    have hnc : c∉Q := by
      intro h
      exact (Finset.mem_erase.mp (hsub h)).1 rfl
    refine ⟨hnc,hcard,?_⟩
    unfold Szabo272.Qk
    refine ⟨?_,Finset.insert_subset hc (hsub.trans (Finset.erase_subset _ _)),?_⟩
    · rw [Finset.card_insert_of_notMem hnc,hcard]
    · intro U hU hUS hQU
      apply hbad
      have hnU : U.Nonempty := ⟨c,hQU (Finset.mem_insert_self _ _)⟩
      exact ⟨U,hUS,(actual_AP_iff_LTS hnU).mpr hU,hQU⟩
  · rintro ⟨hnc,hcard,hbad⟩
    unfold Szabo272.Qk at hbad
    refine ⟨hcard,?_,?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨by intro he;exact hnc (he ▸ hx),
        hbad.2.1 (Finset.mem_insert_of_mem hx)⟩
    · rintro ⟨U,hUS,hU,hQU⟩
      have hnU : U.Nonempty := ⟨c,hQU (Finset.mem_insert_self _ _)⟩
      exact hbad.2.2 U ((actual_AP_iff_LTS hnU).mp hU) hUS hQU

lemma exists_witness_pair {S : Finset ℕ} {c : ℕ}
    (hC : IsCrooked S) (hc : c∈S) : ∃ Q,IsWitnessPair S c Q := by
  have hnot := (crooked_iff_LTS ⟨c,hc⟩).mp hC
  obtain ⟨x,y,hx,hy,hxc,hyc,hxy,hbad⟩ := Szabo272.Vs hc hnot
  let Q : Finset ℕ := {x,y}
  have hQ : Q∈Szabo272.Qs c S := (Szabo272.Wm c S Q).mpr
    ⟨by simp [Q,hxc.symm,hyc.symm],by simp [Q,hxy],hbad⟩
  exact ⟨Q,(witness_iff_Qs hc).mpr hQ⟩

lemma actual_admissible_subfamily {n : ℕ} {F G : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hGF : G⊆F) : Erdos272.IsArithInterSet n G :=
  ⟨hGF.trans hF.1,fun S hS T hT hne=>hF.2 (hGF hS) (hGF hT) hne⟩

lemma actual_inter_nonempty {n : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hS : S∈F) (hT : T∈F) (hne : S≠T) :
    (S∩T).Nonempty := by
  obtain ⟨l,hl,hAP⟩ := hF.2 hS hT hne
  by_contra hno
  have hzero := Finset.not_nonempty_iff_eq_empty.mp hno
  rw [hzero] at hAP
  exact Set.not_isAPOfLength_empty hl (by simpa using hAP)

lemma witness_pair_private {n c : ℕ} {F : Finset (Finset ℕ)} {S T Q : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hS : S∈F) (hT : T∈F)
    (hcS : c∈S) (hcT : c∈T) (hQ : IsWitnessPair S c Q) (hQT : Q⊆T) : T=S := by
  by_contra hne
  obtain ⟨l,hl,hAP⟩ := hF.2 hS hT (fun h=>hne h.symm)
  apply hQ.2.2
  refine ⟨S∩T,Finset.inter_subset_left,⟨l,hAP⟩,?_⟩
  apply Finset.insert_subset (Finset.mem_inter.mpr ⟨hcS,hcT⟩)
  exact Finset.subset_inter (hQ.2.1.trans (Finset.erase_subset _ _)) hQT

/-- Uniform actual private-witness exceptions using only the licensed prior. -/
theorem witness_missing_avoider_card {n c : ℕ} {F C : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 1≤n) (hF : Erdos272.IsArithInterSet n F) (hCF : C⊆F)
    (hc : ∀ S∈C,c∈S) (hC : ∀ S∈C,IsCrooked S)
    (hB : B∈F) (hcB : c∉B) :
    ((C.filter (fun S=>¬∃ Q,IsWitnessPair S c Q ∧ (Q∩B).Nonempty)).card:ℝ)≤
      8*(512:ℝ)^6*(n:ℝ)^((7:ℝ)/5) := by
  classical
  have hBsub : B⊆(Icc 1 n).erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨by intro he;exact hcB (he ▸ hx),
      Finset.mem_powerset.mp (hF.1 hB) hx⟩
  have hmet : ∀ S∈C,(S∩B).Nonempty := by
    intro S hS
    exact actual_inter_nonempty hF (hCF hS) hB
      (by intro he;exact hcB (he ▸ hc S hS))
  have hbound := Szabo272.Qw n c hn C B (actual_admissible_subfamily hF hCF)
    (fun S hS=>(crooked_iff_LTS ⟨c,hc S hS⟩).mp (hC S hS)) hc hBsub hmet
  have heq : C.filter (fun S=>¬∃ Q,IsWitnessPair S c Q ∧ (Q∩B).Nonempty)=
      C\Szabo272.Qa c B C := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_sdiff,Szabo272.Qp]
    constructor
    · rintro ⟨hS,hno⟩
      refine ⟨hS,?_⟩
      rintro ⟨_,Q,hQ,hQB⟩
      exact hno ⟨Q,(witness_iff_Qs (hc S hS)).mpr hQ,hQB⟩
    · rintro ⟨hS,hno⟩
      refine ⟨hS,?_⟩
      rintro ⟨Q,hQ,hQB⟩
      exact hno ⟨hS,Q,(witness_iff_Qs (hc S hS)).mp hQ,hQB⟩
  rwa [heq]

/-- Actual omission-square bound, with a licensed uniform o(n²) error. -/
theorem avoider_omission_square {n c : ℕ} {F C : Finset (Finset ℕ)} {B : Finset ℕ}
    (hn : 1≤n) (hcI : c∈Icc 1 n)
    (hF : Erdos272.IsArithInterSet n F) (hCF : C⊆F)
    (hc : ∀ S∈C,c∈S) (hC : ∀ S∈C,IsCrooked S)
    (hB : B∈F) (hcB : c∉B) :
    ((n:ℝ)-B.card)^2≤(n:ℝ)^2-2*(C.card:ℝ)+
      16*(512:ℝ)^6*(n:ℝ)^((7:ℝ)/5) := by
  have hBsub : B⊆(Icc 1 n).erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨by intro he;exact hcB (he ▸ hx),
      Finset.mem_powerset.mp (hF.1 hB) hx⟩
  have hmet : ∀ S∈C,(S∩B).Nonempty := by
    intro S hS
    exact actual_inter_nonempty hF (hCF hS) hB
      (by intro he;exact hcB (he ▸ hc S hS))
  have h := Szabo272.Q6 n c hn hcI C B (actual_admissible_subfamily hF hCF)
    (fun S hS=>(crooked_iff_LTS ⟨c,hc S hS⟩).mp (hC S hS)) hc hBsub hmet
  nlinarith only [h]

end Erdos272Licensed
