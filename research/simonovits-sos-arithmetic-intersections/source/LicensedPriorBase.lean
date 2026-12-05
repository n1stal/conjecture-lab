/- Independent elementary interface for a future licence-compatible #272
   build. No JenW1N source imported or redistributed. Source-only draft;
   use in an isolated alternate tree, not alongside the private prior. -/
module
public import LicensedWitnessBridge

@[expose] public section
namespace Erdos272Prior
open Finset Filter Asymptotics
open scoped Classical

abbrev IsCrooked := Erdos272Licensed.IsCrooked
abbrev IsWitnessPair := Erdos272Licensed.IsWitnessPair

theorem admissible_subfamily {n : ℕ} {F G : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hG : G⊆F) :
    Erdos272.IsArithInterSet n G :=
  Erdos272Licensed.actual_admissible_subfamily hF hG

theorem arithInter_nonempty {n : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hS : S∈F) (hT : T∈F) (hne : S≠T) :
    (S∩T).Nonempty := Erdos272Licensed.actual_inter_nonempty hF hS hT hne

theorem exists_witness_pair {S : Finset ℕ} {c : ℕ} (hC : IsCrooked S) (hc : c∈S) :
    ∃ Q,IsWitnessPair S c Q := Erdos272Licensed.exists_witness_pair hC hc

theorem witness_pair_private {n c : ℕ} {F : Finset (Finset ℕ)} {S T Q : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hS : S∈F) (hT : T∈F)
    (hcS : c∈S) (hcT : c∈T) (hQ : IsWitnessPair S c Q) (hQT : Q⊆T) : T=S :=
  Erdos272Licensed.witness_pair_private hF hS hT hcS hcT hQ hQT

private lemma cardSetBounded (N : ℕ) : BddAbove
    {m : ℕ | ∃ F : Finset (Finset ℕ), ∃ _ : Erdos272.IsArithInterSet N F, F.card=m} := by
  refine ⟨((Icc 1 N).powerset).card,?_⟩
  rintro m ⟨F,hF,rfl⟩
  exact Finset.card_le_card hF.1

private lemma cardSetNonempty (N : ℕ) :
    {m : ℕ | ∃ F : Finset (Finset ℕ), ∃ _ : Erdos272.IsArithInterSet N F, F.card=m}.Nonempty := by
  refine ⟨0,∅,?_ ,rfl⟩
  simp [Erdos272.IsArithInterSet]

theorem max_is_attained (N : ℕ) :
    ∃ F : Finset (Finset ℕ), Erdos272.IsArithInterSet N F ∧
      F.card=Erdos272.maxArithInterCard N := by
  have h := Nat.sSup_mem (cardSetNonempty N) (cardSetBounded N)
  obtain ⟨F,hF,he⟩ := h
  exact ⟨F,hF,he⟩

theorem card_le_max {N : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet N F) : F.card≤Erdos272.maxArithInterCard N :=
  le_csSup (cardSetBounded N) ⟨F,hF,rfl⟩

def natAP (a d k : ℕ) : Finset ℕ := (range k).image (fun i=>a+i*d)

@[simp] theorem mem_natAP {a d k x : ℕ} :
    x∈natAP a d k ↔ ∃ i<k,a+i*d=x := by
  simp [natAP]

lemma natAP_card {a d k : ℕ} (hd : 0<d) : (natAP a d k).card=k := by
  unfold natAP
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j heq
    apply Nat.eq_of_mul_eq_mul_right hd
    exact Nat.add_left_cancel heq

theorem natAP_isAP {a d k : ℕ} (hd : 0<d) :
    (natAP a d k:Set ℕ).IsAPOfLength k := by
  refine ⟨a,d,?_ ,?_⟩
  · rw [ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard,natAP_card hd]
  · ext x
    change x∈natAP a d k ↔ _
    rw [mem_natAP]
    simp only [Set.mem_setOf_eq, smul_eq_mul]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,by exact_mod_cast hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,by exact_mod_cast hi,rfl⟩

theorem nat_ap_eq_natAP {S : Finset ℕ} {l : ℕ∞}
    (hAP : (S:Set ℕ).IsAPOfLength l) (hcard : 2≤S.card) :
    ∃ a d : ℕ,0<d ∧ S=natAP a d S.card := by
  obtain ⟨a,d,hk,he⟩ := hAP
  rw [ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard] at hk
  subst l
  have hrep : S=natAP a d S.card := by
    ext x
    change x∈(S:Set ℕ) ↔ x∈natAP a d S.card
    rw [he,mem_natAP]
    simp only [Set.mem_setOf_eq,smul_eq_mul]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,by exact_mod_cast hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,by exact_mod_cast hi,rfl⟩
  have hd : 0<d := by
    by_contra h
    have hd0 : d=0 := by omega
    have hsub : S⊆({a}:Finset ℕ) := by
      intro x hx
      rw [hrep,mem_natAP] at hx
      obtain ⟨i,hi,hh⟩ := hx
      simpa [hd0] using hh.symm
    have hb := Finset.card_le_card hsub
    simp at hb
    omega
  exact ⟨a,d,hd,hrep⟩

theorem nonempty_small_isAP {S : Finset ℕ} (hne : S.Nonempty) (hsmall : S.card≤2) :
    ∃ l>0,(S:Set ℕ).IsAPOfLength l := by
  have hp : 0<S.card := Finset.card_pos.mpr hne
  have ht : S.card=1 ∨ S.card=2 := by omega
  rcases ht with h|h
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨1,by norm_num,?_⟩
    exact Set.IsAPOfLength.one.mpr ⟨a,by simp⟩
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h
    refine ⟨2,by norm_num,?_⟩
    rw [Finset.coe_pair]
    rcases lt_or_gt_of_ne huv with huv|hvu
    · exact Nat.isAPOfLength_pair huv
    · rw [Set.pair_comm]
      exact Nat.isAPOfLength_pair hvu

def ConsecutiveIn (S : Finset ℕ) (u v : ℕ) : Prop :=
  u∈S ∧ v∈S ∧ u<v ∧ ∀ x∈S,¬(u<x ∧ x<v)

theorem ConsecutiveIn.subset {S T : Finset ℕ} {u v : ℕ}
    (h : ConsecutiveIn S u v) (hTS : T⊆S) (hu : u∈T) (hv : v∈T) :
    ConsecutiveIn T u v :=
  ⟨hu,hv,h.2.2.1,fun x hx=>h.2.2.2 x (hTS hx)⟩

theorem ConsecutiveIn.card_ge_two {S : Finset ℕ} {u v : ℕ}
    (h : ConsecutiveIn S u v) : 2≤S.card := by
  have hsub : ({u,v}:Finset ℕ)⊆S := by simp [Finset.insert_subset_iff,h.1,h.2.1]
  have hcard := Finset.card_le_card hsub
  have hne : u∉({v}:Finset ℕ) := by simpa only [Finset.mem_singleton] using h.2.2.1.ne
  rwa [Finset.card_insert_of_notMem hne,Finset.card_singleton] at hcard

theorem ConsecutiveIn.inter {S T : Finset ℕ} {u v : ℕ}
    (h : ConsecutiveIn S u v) (hu : u∈T) (hv : v∈T) : ConsecutiveIn (S∩T) u v :=
  h.subset Finset.inter_subset_left (Finset.mem_inter.mpr ⟨h.1,hu⟩)
    (Finset.mem_inter.mpr ⟨h.2.1,hv⟩)

theorem natAP_step_of_consecutive {a d k u v : ℕ} (hd : 0<d)
    (h : ConsecutiveIn (natAP a d k) u v) : d=v-u := by
  obtain ⟨i,hi,hu⟩ := mem_natAP.mp h.1
  obtain ⟨j,hj,hv⟩ := mem_natAP.mp h.2.1
  have huv := h.2.2.1
  have hij : i<j := by
    by_contra hn
    have hm := Nat.mul_le_mul_right d (Nat.le_of_not_gt hn)
    omega
  have hij' : j=i+1 := by
    by_contra hne
    have hik : i+1<j := by omega
    have hx : a+(i+1)*d∈natAP a d k := mem_natAP.mpr ⟨i+1,hik.trans hj,rfl⟩
    have hlt := Nat.mul_lt_mul_of_pos_right hik hd
    rw [Nat.add_mul,one_mul] at hlt
    exact h.2.2.2 _ hx (by rw [Nat.add_mul,one_mul];omega)
  subst j
  rw [Nat.add_mul,one_mul] at hv
  omega

def anchorDistance (c p : ℕ) : ℕ := max c p-min c p

theorem anchorDistance_pos {c p : ℕ} (hne : c≠p) : 0<anchorDistance c p := by
  unfold anchorDistance
  omega

theorem natAP_dvd_anchorDistance {a d k c x : ℕ}
    (hc : c∈natAP a d k) (hx : x∈natAP a d k) : d∣anchorDistance c x := by
  obtain ⟨i,hi,hu⟩ := mem_natAP.mp hc
  obtain ⟨j,hj,hv⟩ := mem_natAP.mp hx
  rcases le_total i j with h|h
  · have hcx : c≤x := by have hh := Nat.mul_le_mul_right d h;omega
    refine ⟨j-i,?_⟩
    rw [anchorDistance,max_eq_right hcx,min_eq_left hcx,←hu,←hv,Nat.add_sub_add_left,
      ←Nat.sub_mul,Nat.mul_comm]
  · have hxc : x≤c := by have hh := Nat.mul_le_mul_right d h;omega
    refine ⟨i-j,?_⟩
    rw [anchorDistance,max_eq_left hxc,min_eq_right hxc,←hu,←hv,Nat.add_sub_add_left,
      ←Nat.sub_mul,Nat.mul_comm]

theorem insert_injective_fixed_card {α : Type*} [DecidableEq α] {c : α}
    {S T : Finset α} (hcard : S.card=T.card) (heq : insert c S=insert c T) : S=T := by
  have herase : S.erase c=T.erase c := by
    have h := congrArg (fun U : Finset α=>U.erase c) heq
    simpa using h
  have hmem : c∈S ↔ c∈T := by
    constructor
    · intro hs
      by_contra ht
      have h1 := Finset.card_erase_of_mem hs
      have h2 : T.erase c=T := Finset.erase_eq_of_notMem ht
      rw [herase,h2,hcard] at h1
      have hp : 0<S.card := Finset.card_pos.mpr ⟨c,hs⟩
      omega
    · intro ht
      by_contra hs
      have h1 := Finset.card_erase_of_mem ht
      have h2 : S.erase c=S := Finset.erase_eq_of_notMem hs
      rw [←herase,h2,←hcard] at h1
      have hp : 0<T.card := Finset.card_pos.mpr ⟨c,ht⟩
      omega
  ext x
  by_cases hx : x=c
  · subst x
    exact hmem
  · constructor
    · intro hxS
      have hh : x∈S.erase c := Finset.mem_erase.mpr ⟨hx,hxS⟩
      rw [herase] at hh
      exact (Finset.mem_erase.mp hh).2
    · intro hxT
      have hh : x∈T.erase c := Finset.mem_erase.mpr ⟨hx,hxT⟩
      rw [←herase] at hh
      exact (Finset.mem_erase.mp hh).2

theorem small_common_point_card_le {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {U : Finset α} {c : α}
    (hsub : ∀ S∈F,S⊆U) (hc : ∀ S∈F,c∈S)
    (hsmall : ∀ S∈F,S.card≤2) : F.card≤U.card := by
  have hcover : F⊆U.image (fun x=>({c,x}:Finset α)) := by
    intro S hS
    have hs := hc S hS
    have hc' := Finset.card_erase_of_mem hs
    have hcard := hsmall S hS
    by_cases hn : (S.erase c).Nonempty
    · have he : (S.erase c).card=1 := by
        have hpos := Finset.card_pos.mpr hn
        omega
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp he
      have hmem : x∈S := by
        apply Finset.mem_of_mem_erase (a:=c)
        rw [hx]
        simp
      exact Finset.mem_image.mpr ⟨x,hsub S hS hmem,by rw [←hx,Finset.insert_erase hs]⟩
    · have hE := Finset.not_nonempty_iff_eq_empty.mp hn
      have hS' : S={c} := by rw [←Finset.insert_erase hs,hE];rfl
      refine Finset.mem_image.mpr ⟨c,hsub S hS hs,?_⟩
      simp [hS']
  exact (Finset.card_le_card hcover).trans Finset.card_image_le

end Erdos272Prior
