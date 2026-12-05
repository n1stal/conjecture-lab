module
public import SSExtTickets
public import SSExtSaturation
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem mid_anomalies_in_fringe {L k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k)
    (hu : n≤L*u) (hv : n≤L*(n-v+1)) (huv : u<v) (hvn : v≤n) (hn : 0<n)
    {S : Finset ℕ} (hS : S∈croatPart F)
    (E : NativeExtension S (S∩Icc u v)) :
    S\E.P⊆fringeSet n (L*(missingSupersets n u v F).card/n) := by
  classical
  let t := (missingSupersets n u v F).card
  let m := L*t/n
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
    have hnv : n≤L*(n-v+1) := hv
    have hm0 := Nat.mul_le_mul_left x hnv
    have hm1 := Nat.mul_le_mul_left L ht
    have hmul : x*n≤L*t := by nlinarith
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
    have hnu : n≤L*u := hu
    have hm0 := Nat.mul_le_mul_right (n-x+1) hnu
    have hm1 := Nat.mul_le_mul_left L ht
    have hmul : (n-x+1)*n≤L*t := by nlinarith
    have hxm : n-x+1≤m := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr hmul
    exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨by omega,hxN.2⟩))


theorem mid_fringe_card_any (n m : ℕ) : (fringeSet n m).card≤2*m := by
  unfold fringeSet
  calc _ ≤ (Icc 1 m).card+(Icc (n-m+1) n).card := card_union_le _ _
       _ ≤ _ := by rw [Nat.card_Icc,Nat.card_Icc];omega

theorem mid_native_prefix {T : Finset ℕ} {d k : ℕ} (hT : HasStep T d) (hk : k≤T.card) :
    ∃ a : ℕ, ∀ j : ℕ, j<k → a+d*j∈T := by
  obtain ⟨_,_,r,b,_,hr⟩:=hT
  refine ⟨r+d*b,?_⟩
  intro j hj
  apply Eq.mpr (congrArg (fun A : Finset ℕ=>r+d*b+d*j∈A) hr)
  exact mem_nativeAP.mpr ⟨b+j,by omega,by omega,by ring⟩

theorem mid_ticket_conflict {k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) {S V : Finset ℕ} (hS : S∈F) (hV : V∈F) (hne : S≠V)
    (E : NativeExtension S (S∩Icc u v)) {x y : ℕ}
    (hx : x∈S\E.P) (hxV : x∈V)
    (hy : y∈S∩Icc u v) (hy' : y+E.d∈S∩Icc u v)
    (hyV : y∈V) (hy'V : y+E.d∈V) : False := by
  have hgap : ∀ w∈S,y<w→w<y+E.d→False := by
    intro w hw hlo hhi
    have wU : w∈Icc u v := mem_Icc.mpr ⟨(mem_Icc.mp (mem_inter.mp hy).2).1.trans hlo.le,
      hhi.le.trans (mem_Icc.mp (mem_inter.mp hy').2).2⟩
    exact hasStep_gap E.step0 hy (mem_inter.mpr ⟨hw,wU⟩) hlo hhi
  obtain ⟨l,_,hl⟩:=hF.1.2 hS hV hne
  have hinc:=E.contains_ap_from_gap (Q:=S∩V) ⟨l,hl⟩ inter_subset_left
    (E.contains0 hy) (mem_inter.mpr ⟨(mem_inter.mp hy).1,hyV⟩)
    (mem_inter.mpr ⟨(mem_inter.mp hy').1,hy'V⟩) hgap
  exact (mem_sdiff.mp hx).2 (hinc (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hxV⟩))

end SimonovitsSos

