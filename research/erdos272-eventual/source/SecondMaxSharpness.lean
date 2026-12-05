/- Actual sharp nonstar construction and combined full eventual endpoint. -/
module
public import SecondMaxDenseFinal
public import LowerConstruction

@[expose] public section
namespace Erdos272Eventual
open Finset Filter Erdos272Prior
open scoped Classical

noncomputable def nonstarSharp (n : ℕ) : Finset (Finset ℕ) :=
  insert ((Icc 1 n).erase 1) ((smallStar n 1).erase {1})

lemma nonstarSharp_card {n : ℕ} (hn : 3≤n) :
    (nonstarSharp n).card=n.choose 2+1 := by
  classical
  have hc : 1∈Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hS : ({1}:Finset ℕ)∈smallStar n 1 := Finset.mem_insert_self _ _
  have hnot : (Icc 1 n).erase 1∉(smallStar n 1).erase {1} := by
    intro h
    have hh := (smallStar_specs hc (Finset.mem_erase.mp h).2).2.1
    exact (Finset.mem_erase.mp hh).1 rfl
  rw [nonstarSharp,Finset.card_insert_of_notMem hnot,Finset.card_erase_of_mem hS,
    smallStar_card]
  omega

lemma nonstarSharp_mem_pair {n x : ℕ} (hx : x∈Icc 1 n) (hx1 : x≠1) :
    ({1,x}:Finset ℕ)∈(smallStar n 1).erase {1} := by
  have hc : 1∈Icc 1 n := by
    have := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  apply Finset.mem_erase.mpr
  refine ⟨?_,?_⟩
  · intro he
    have h : x∈({1}:Finset ℕ) := he ▸ (by simp : x∈({1,x}:Finset ℕ))
    exact hx1 (Finset.mem_singleton.mp h)
  · apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨({1,x}:Finset ℕ),?_ ,by simp⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hx),
      by simp [hx1.symm]⟩

lemma nonstarSharp_empty_kernel {n : ℕ} (hn : 3≤n) :
    ∀ c∈Icc 1 n,∃ S∈nonstarSharp n,c∉S := by
  intro c hc
  by_cases h : c=1
  · refine ⟨(Icc 1 n).erase 1,Finset.mem_insert_self _ _,?_⟩
    simpa [h]
  · let U := ((Icc 1 n).erase 1).erase c
    have hc1 : 1∈Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    have hc' : c∈(Icc 1 n).erase 1 := Finset.mem_erase.mpr ⟨h,hc⟩
    have hpos : 0<U.card := by
      unfold U
      rw [Finset.card_erase_of_mem hc',Finset.card_erase_of_mem hc1]
      simp
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxc,hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hx1,hxI⟩ := Finset.mem_erase.mp hx'
    exact ⟨{1,x},Finset.mem_insert_of_mem (nonstarSharp_mem_pair hxI hx1),
      by simp [h,hxc.symm]⟩

lemma nonstarSharp_admissible {n : ℕ} (hn : 3≤n) :
    Erdos272.IsArithInterSet n (nonstarSharp n) := by
  classical
  let B := (Icc 1 n).erase 1
  let G := (smallStar n 1).erase {1}
  have hc : 1∈Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hGspec : ∀ S∈G,S⊆Icc 1 n ∧ 1∈S ∧ S.card≤3 :=
    fun S hS=>smallStar_specs hc (Finset.mem_erase.mp hS).2
  have hG : Erdos272.IsArithInterSet n G :=
    small_star_admissible (fun S hS=>Finset.mem_powerset.mpr (hGspec S hS).1)
      (fun S hS=>(hGspec S hS).2.1) (fun S hS=>(hGspec S hS).2.2)
  have hcross : ∀ S∈G,APPositive (S∩B) := by
    intro S hS
    have hSspec := hGspec S hS
    have he : S∩B=S.erase 1 := by
      ext x
      simp only [B,Finset.mem_inter,Finset.mem_erase]
      exact ⟨fun hh=>⟨hh.2.1,hh.1⟩,fun hh=>⟨hh.2,hh.1,hSspec.1 hh.2⟩⟩
    rw [he]
    have hne : (S.erase 1).Nonempty := by
      by_contra hh
      have hE := Finset.not_nonempty_iff_eq_empty.mp hh
      have hS' : S={1} := by rw [←Finset.insert_erase hSspec.2.1,hE];rfl
      exact (Finset.mem_erase.mp hS).1 hS'
    have hcard : (S.erase 1).card≤2 := by
      rw [Finset.card_erase_of_mem hSspec.2.1]
      omega
    exact nonempty_small_isAP hne hcard
  refine ⟨?_,?_⟩
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl|hSG
    · exact Finset.mem_powerset.mpr (Finset.erase_subset _ _)
    · exact hG.1 hSG
  · intro S hS T hT hne
    rcases Finset.mem_insert.mp hS with rfl|hSG <;>
      rcases Finset.mem_insert.mp hT with rfl|hTG
    · exact (hne rfl).elim
    · rw [Finset.inter_comm]
      exact hcross T hTG
    · exact hcross S hSG
    · exact hG.2 hSG hTG hne

theorem eventual_exact_nonstar_second_maximum :
    ∀ᶠ n : ℕ in atTop,
      (∀ F : Finset (Finset ℕ),Erdos272.IsArithInterSet n F →
        (∀ c∈Icc 1 n,∃ S∈F,c∉S) → F.card≤n.choose 2+1) ∧
      ∃ F : Finset (Finset ℕ),Erdos272.IsArithInterSet n F ∧
        (∀ c∈Icc 1 n,∃ S∈F,c∉S) ∧ F.card=n.choose 2+1 := by
  filter_upwards [eventually_nonstar_bound,eventually_ge_atTop (3:ℕ)] with n h hn
  exact ⟨h,nonstarSharp n,nonstarSharp_admissible hn,
    nonstarSharp_empty_kernel hn,nonstarSharp_card hn⟩

#print axioms second_bound_few_avoiders
#print axioms eventual_exact_nonstar_second_maximum
end Erdos272Eventual
