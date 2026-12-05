module
public import SSExtStrips
public import SSExtExtension

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

noncomputable def missingSupersets (n u v : ℕ) (F : Finset (Finset ℕ)) : Finset (ℕ×ℕ) :=
  ((Icc 1 u).product (Icc v n)).filter fun p => Icc p.1 p.2∉F

def fringeSet (n m : ℕ) : Finset ℕ := Icc 1 m ∪ Icc (n-m+1) n

def safeSet (n m : ℕ) : Finset ℕ := Icc (m+1) (n-m)

lemma leftRight_interval_sub {a b u v : ℕ} (ha : a≤u) (hb : v≤b) :
    Icc u v⊆Icc a b := by
  intro x hx
  have hh:=mem_Icc.mp hx
  exact mem_Icc.mpr ⟨ha.trans hh.1,hh.2.trans hb⟩

lemma missingSupersets_inj {n u v : ℕ} {F : Finset (Finset ℕ)} (huv : u<v) :
    Set.InjOn (fun p : ℕ×ℕ=>Icc p.1 p.2) (missingSupersets n u v F) := by
  intro p hp q hq he
  change Icc p.1 p.2=Icc q.1 q.2 at he
  have hp' := mem_product.mp (mem_filter.mp hp).1
  have hq' := mem_product.mp (mem_filter.mp hq).1
  have hpab : p.1≤p.2 := by have :=(mem_Icc.mp hp'.1).2; have :=(mem_Icc.mp hp'.2).1; omega
  have hqab : q.1≤q.2 := by have :=(mem_Icc.mp hq'.1).2; have :=(mem_Icc.mp hq'.2).1; omega
  have hp1 : p.1∈Icc q.1 q.2 := by rw [←he]; exact mem_Icc.mpr ⟨le_rfl,hpab⟩
  have hq1 : q.1∈Icc p.1 p.2 := by rw [he]; exact mem_Icc.mpr ⟨le_rfl,hqab⟩
  have hp2 : p.2∈Icc q.1 q.2 := by rw [←he]; exact mem_Icc.mpr ⟨hpab,le_rfl⟩
  have hq2 : q.2∈Icc p.1 p.2 := by rw [he]; exact mem_Icc.mpr ⟨hqab,le_rfl⟩
  exact Prod.ext (by have :=(mem_Icc.mp hp1).1; have :=(mem_Icc.mp hq1).1; omega)
    (by have :=(mem_Icc.mp hp2).2; have :=(mem_Icc.mp hq2).2; omega)

/-- Replace every Croatian row by all missing supersets of the actual unit
row U. This is an actual admissible family of progressions. -/
theorem missingSupersets_le_croat {k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsExtremalK k n F) (hk : 2≤k) (hbig : 2≤F.card)
    (hU : Icc u v∈F) (huv : u<v) :
    (missingSupersets n u v F).card≤(croatPart F).card := by
  classical
  let U := Icc u v
  let T := missingSupersets n u v F
  let B := T.image (fun p=>Icc p.1 p.2)
  let G := apPart F∪B
  have hUcard : k≤U.card := ext_row_card hF.1 hbig hU
  have hB : ∀ S∈B, S⊆Icc 1 n ∧ IsProg S ∧ U⊆S ∧ S∉F := by
    intro S hS
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
    obtain ⟨hpR,hno⟩:=mem_filter.mp hp
    have hpa := mem_Icc.mp (mem_product.mp hpR).1
    have hpb := mem_Icc.mp (mem_product.mp hpR).2
    have hsub : Icc p.1 p.2⊆Icc 1 n := leftRight_interval_sub hpa.1 hpb.2
    have hab : p.1<p.2 := by omega
    exact ⟨hsub,hasStep_prog (interval_hasStep hab),leftRight_interval_sub hpa.2 hpb.1,hno⟩
  have hprog : ∀ S∈G,IsProg S := by
    intro S hS
    rcases mem_union.mp hS with ha|hb
    · exact (mem_filter.mp ha).2
    · exact (hB S hb).2.1
  have hground : ∀ S∈G,S⊆Icc 1 n := by
    intro S hS
    rcases mem_union.mp hS with ha|hb
    · exact ext_row_ground hF.1 (mem_filter.mp ha).1
    · exact (hB S hb).1
  have hit_old {S T : Finset ℕ} (hS : S∈B) (hT : T∈apPart F) :
      k≤(S∩T).card := by
    have hUT : k≤(U∩T).card := by
      by_cases he : U=T
      · subst T
        simpa using hUcard
      · exact hF.1.2 U hU T (mem_filter.mp hT).1 he
    exact hUT.trans (card_le_card (inter_subset_inter (hB S hS).2.2.1 Subset.rfl))
  have hcap : ∀ S∈G,∀ T∈G,S≠T→k≤(S∩T).card := by
    intro S hS T hT hne
    rcases mem_union.mp hS with hs|hs <;> rcases mem_union.mp hT with ht|ht
    · exact hF.1.2 S (mem_filter.mp hs).1 T (mem_filter.mp ht).1 hne
    · rw [inter_comm]
      exact hit_old ht hs
    · exact hit_old hs ht
    · exact hUcard.trans (card_le_card (subset_inter (hB S hs).2.2.1 (hB T ht).2.2.1))
  have hG : AdmissibleK k n G := by
    refine ⟨⟨fun S hS=>mem_powerset.mpr (hground S hS),?_⟩,hcap⟩
    intro S hS T hT hne
    exact ap_inter_positive (hprog S hS) (hprog T hT) (hk.trans (hcap S hS T hT hne))
  have hdis : Disjoint (apPart F) B := by
    apply disjoint_left.mpr
    intro S hs ht
    exact (hB S ht).2.2.2 (mem_filter.mp hs).1
  have hBcard : B.card=T.card := Finset.card_image_of_injOn (missingSupersets_inj huv)
  have hGc : G.card = (apPart F).card+T.card := by
    change (apPart F∪B).card=_
    rw [card_union_of_disjoint hdis,hBcard]
  have hfc : (apPart F).card+(croatPart F).card=F.card :=
    Finset.card_filter_add_card_filter_not (s:=F) IsProg
  have hle := hF.2 G hG
  rw [hGc,←hfc] at hle
  change (apPart F).card+(missingSupersets n u v F).card≤(apPart F).card+(croatPart F).card at hle
  omega

lemma fringe_card_le {n m : ℕ} (hm : m≤n) : (fringeSet n m).card≤2*m := by
  unfold fringeSet
  calc
    _ ≤ (Icc 1 m).card+(Icc (n-m+1) n).card := card_union_le _ _
    _ ≤ _ := by rw [Nat.card_Icc,Nat.card_Icc]; omega

/-- Actual anomalies occur only in a fringe whose width is paid by missing
supersets of U. A constant 16 instead of the paper's 4 handles integer margins. -/
theorem anomalies_in_fringe {k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k)
    (hu : n/8≤u) (hv : v≤n-n/8) (huv : u<v) (hn : 16≤n)
    {S : Finset ℕ} (hS : S∈croatPart F)
    (E : NativeExtension S (S∩Icc u v)) :
    S\E.P⊆fringeSet n (16*(missingSupersets n u v F).card/n) := by
  classical
  let t := (missingSupersets n u v F).card
  let m := 16*t/n
  intro x hx
  change x∈fringeSet n m
  have hxS := (mem_sdiff.mp hx).1
  have hxP := (mem_sdiff.mp hx).2
  have hxN := mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1 hxS)
  have hxout : x∉Icc u v := fun hh=>hxP (E.contains0 (mem_inter.mpr ⟨hxS,hh⟩))
  by_cases hxu : x<u
  · let Q := (Icc 1 x).product (Icc v n)
    have hsub : Q⊆missingSupersets n u v F := by
      intro p hp
      have ha := mem_Icc.mp (mem_product.mp hp).1
      have hb := mem_Icc.mp (mem_product.mp hp).2
      have hpa : p.1≤u := by omega
      have hpab : p.1<p.2 := by omega
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha.1,hpa⟩,mem_Icc.mpr hb⟩,?_⟩
      exact anomaly_forbids_interval hF hk hS E hx
        (leftRight_interval_sub hpa hb.1) ⟨u,v,rfl⟩ (mem_Icc.mpr ⟨ha.2,by omega⟩) hpab
    have ht := card_le_card hsub
    change Q.card≤t at ht
    have hcard : Q.card=x*(n-v+1) := by simp [Q,Nat.card_Icc]; omega
    rw [hcard] at ht
    have hnv : n≤16*(n-v+1) := by omega
    have hm0 := Nat.mul_le_mul_left x hnv
    have hm1 := Nat.mul_le_mul_left 16 ht
    have hmul : x*n≤16*t := by nlinarith
    have hxm : x≤m := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr hmul
    exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hxN.1,hxm⟩))
  · have hvx : v<x := by
      by_contra hnot
      exact hxout (mem_Icc.mpr ⟨by omega,by omega⟩)
    let Q := (Icc 1 u).product (Icc x n)
    have hsub : Q⊆missingSupersets n u v F := by
      intro p hp
      have ha := mem_Icc.mp (mem_product.mp hp).1
      have hb := mem_Icc.mp (mem_product.mp hp).2
      have hvp : v≤p.2 := by omega
      have hpab : p.1<p.2 := by omega
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ha,mem_Icc.mpr ⟨hvp,hb.2⟩⟩,?_⟩
      exact anomaly_forbids_interval hF hk hS E hx
        (leftRight_interval_sub ha.2 hvp) ⟨u,v,rfl⟩ (mem_Icc.mpr ⟨by omega,hb.1⟩) hpab
    have ht:=card_le_card hsub
    change Q.card≤t at ht
    have hcard : Q.card=u*(n-x+1) := by simp [Q,Nat.card_Icc]; omega
    rw [hcard] at ht
    have hnu : n≤16*u := by omega
    have hm0 := Nat.mul_le_mul_right (n-x+1) hnu
    have hm1 := Nat.mul_le_mul_left 16 ht
    have hmul : (n-x+1)*n≤16*t := by nlinarith
    have hxm : n-x+1≤m := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr hmul
    exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨by omega,hxN.2⟩))

lemma safe_trace_eq {n m : ℕ} {S P : Finset ℕ}
    (hm : m≤n) (hP : P⊆S) (hX : S\P⊆fringeSet n m) :
    S∩safeSet n m=P∩safeSet n m := by
  ext x
  rw [mem_inter,mem_inter]
  constructor
  · intro hx
    refine ⟨?_,hx.2⟩
    by_contra hnot
    have hf:=hX (mem_sdiff.mpr ⟨hx.1,hnot⟩)
    have hj:=mem_Icc.mp hx.2
    rcases mem_union.mp hf with h|h
    · have := (mem_Icc.mp h).2; omega
    · have := (mem_Icc.mp h).1; omega
  · intro hx
    exact ⟨hP hx.1,hx.2⟩

lemma fringe_width_le {n t C : ℕ} (hn : 0<n)
    (ht : t≤C*(n+1)*(n.sqrt+1)) :
    16*t/n≤32*C*(n.sqrt+1) := by
  have hn' : n+1≤2*n := by omega
  have hb:=Nat.mul_le_mul_right (n.sqrt+1) (Nat.mul_le_mul_left C hn')
  have hh:=Nat.mul_le_mul_left 16 (ht.trans hb)
  have hp : 16*t≤(32*C*(n.sqrt+1))*n := by nlinarith
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hp)

lemma centralSafe_sub_safe {n m : ℕ} (hm : m+1≤n/8) :
    centralSafe n⊆safeSet n m := by
  intro x hx
  have h:=mem_Icc.mp hx
  exact mem_Icc.mpr ⟨hm.trans h.1,by omega⟩

end SimonovitsSos
