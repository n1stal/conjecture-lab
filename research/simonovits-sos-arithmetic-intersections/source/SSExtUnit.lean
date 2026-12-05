module
public import SSExtBase

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def unitRect (n c : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 c).product (Icc (c+1) n)

noncomputable def unitMissing (n c : ℕ) (F : Finset (Finset ℕ)) : Finset (ℕ × ℕ) :=
  (unitRect n c).filter fun p => Icc p.1 p.2 ∉ F

noncomputable def unitPresent (n c : ℕ) (F : Finset (Finset ℕ)) : Finset (ℕ × ℕ) :=
  (unitRect n c).filter fun p => Icc p.1 p.2 ∈ F

lemma unitRect_card {n c : ℕ} (hc : c≤n) :
    (unitRect n c).card=c*(n-c) := by
  simp [unitRect,Nat.card_Icc]

lemma unitCell_major {n : ℕ} : n*n ≤ 4*upperCell n 1 := by
  unfold upperCell
  rw [Nat.div_one]
  have h := Nat.mod_add_div ((n+3)^2) 4
  have hm := Nat.mod_lt ((n+3)^2) (by decide : 0<4)
  nlinarith

/-- The first direction has a common adjacent pair; actual interval rows
inject into its two-endpoint rectangle. -/
lemma unit_common_frame {k n : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (hne : (apDir F 1).Nonempty) :
    ∃ c : ℕ, 1≤c ∧ c<n ∧
      (∀ S∈apDir F 1, ∃ u v : ℕ, 1≤u ∧ u≤c ∧ c+1≤v ∧ v≤n ∧ S=Icc u v) ∧
      (apDir F 1).card ≤ (unitPresent n c F).card := by
  classical
  let G := apDir F 1
  have hG : ∀ S∈G, ∃ a b : ℕ, a<b ∧ S=Icc a b := by
    intro S hS
    exact hasStep_one_interval (mem_filter.mp hS).2
  choose lo hi hlt hrep using hG
  let L : Finset ℕ→ℕ := fun S=>if hS:S∈G then lo S hS else 0
  let R : Finset ℕ→ℕ := fun S=>if hS:S∈G then hi S hS else 0
  have hLR : ∀ S∈G,L S<R S ∧ S=Icc (L S) (R S) := by
    intro S hS
    simp only [L,R,dif_pos hS]
    exact ⟨hlt S hS,hrep S hS⟩
  have hdom : ∀ S∈G,1≤L S ∧ R S≤n := by
    intro S hS
    obtain ⟨hh,he⟩:=hLR S hS
    have hsf := (mem_filter.mp hS).1
    have hl : L S∈S := Eq.mpr (congrArg (fun A : Finset ℕ=>L S∈A) he)
      (mem_Icc.mpr ⟨le_rfl,hh.le⟩)
    have hr : R S∈S := Eq.mpr (congrArg (fun A : Finset ℕ=>R S∈A) he)
      (mem_Icc.mpr ⟨hh.le,le_rfl⟩)
    exact ⟨(mem_Icc.mp (ext_row_ground hF hsf hl)).1,
      (mem_Icc.mp (ext_row_ground hF hsf hr)).2⟩
  obtain ⟨S,hSG,hSmax⟩:=G.exists_max_image L hne
  obtain ⟨T,hTG,hTmin⟩:=G.exists_min_image R hne
  let c:=L S
  have hcr : c<R T := by
    by_cases hST:S=T
    · subst T
      exact (hLR S hSG).1
    · have hcard:=hk.trans (hF.2 S (mem_filter.mp hSG).1 T (mem_filter.mp hTG).1 hST)
      obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (show 1<(S∩T).card by omega)
      have hxS := (mem_inter.mp hx).1
      have hxT := (mem_inter.mp hx).2
      have hyS := (mem_inter.mp hy).1
      have hyT := (mem_inter.mp hy).2
      rw [(hLR S hSG).2] at hxS hyS
      rw [(hLR T hTG).2] at hxT hyT
      have h1 := (mem_Icc.mp hxS).1
      have h2 := (mem_Icc.mp hxT).2
      have h3 := (mem_Icc.mp hyS).1
      have h4 := (mem_Icc.mp hyT).2
      change L S < R T
      omega
  have hc : 1≤c ∧ c<n := ⟨(hdom S hSG).1, hcr.trans_le (hdom T hTG).2⟩
  have hframe : ∀ Q∈G,∃ u v : ℕ,1≤u ∧ u≤c ∧ c+1≤v ∧ v≤n ∧ Q=Icc u v := by
    intro Q hQ
    exact ⟨L Q,R Q,(hdom Q hQ).1,hSmax Q hQ,by have := hTmin Q hQ; omega,
      (hdom Q hQ).2,(hLR Q hQ).2⟩
  refine ⟨c,hc.1,hc.2,hframe,?_⟩
  have hsub : G⊆(unitPresent n c F).image (fun p=>Icc p.1 p.2) := by
    intro Q hQ
    obtain ⟨u,v,hu,huc,hcv,hv,he⟩:=hframe Q hQ
    refine mem_image.mpr ⟨(u,v),?_,he.symm⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu,huc⟩,mem_Icc.mpr ⟨hcv,hv⟩⟩,
      by rw [←he]; exact (mem_filter.mp hQ).1⟩
  exact (card_le_card hsub).trans Finset.card_image_le

/-- Eventual quantitative central rectangle, requiring only the unit-direction
instance of the global deficit. No extremality itself is assumed here. -/
theorem unit_dense_frame {k n B : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k)
    (hdef : upperCell n 1 - (apDir F 1).card ≤ B*n*(n.sqrt+1))
    (hn : 1048576*(B+1)*(n.sqrt+1)≤n) :
    ∃ c : ℕ, 1≤c ∧ c<n ∧ n≤3*c ∧ 3*c≤2*n ∧
      (unitMissing n c F).card ≤ B*n*(n.sqrt+1) := by
  let a := (apDir F 1).card
  let q := n.sqrt+1
  have hnpos : 0<n := by nlinarith [Nat.zero_le (B*(n.sqrt+1))]
  have hmajor := unitCell_major (n:=n)
  have hlost : upperCell n 1≤a+B*n*q := by
    change upperCell n 1-(apDir F 1).card≤B*n*q at hdef
    change upperCell n 1 ≤ (apDir F 1).card+B*n*q
    omega
  have hnb : 1048576*(B+1)*q≤n := hn
  have hsmall : 1048576*(B*n*q)≤n*n := by
    have ht:=Nat.mul_le_mul_right n hnb
    nlinarith
  have hap : 0<a := by
    by_contra hh
    have ha0 : a=0 := by omega
    rw [ha0,zero_add] at hlost
    nlinarith [Nat.zero_le (n*n)]
  obtain ⟨c,hc,hcn,hframe,hpresent⟩:=unit_common_frame hF hk (card_pos.mp hap)
  have hpres : (unitPresent n c F).card≤c*(n-c) := by
    rw [←unitRect_card hcn.le]
    exact card_le_card (filter_subset _ _)
  have hsum : c+(n-c)=n := by omega
  have hsumZ : (c:ℤ)+((n-c:ℕ):ℤ)=n := by exact_mod_cast hsum
  have hrect : 4*(c*(n-c))≤n*n := by
    have h : (4:ℤ)*(c:ℤ)*((n-c:ℕ):ℤ)≤(n:ℤ)*(n:ℤ) := by
      rw [←hsumZ]
      nlinarith [sq_nonneg ((c:ℤ)-((n-c:ℕ):ℤ))]
    have hN : 4*c*(n-c)≤n*n := by exact_mod_cast h
    simpa only [Nat.mul_assoc] using hN
  have hrectlo : n*n ≤ 4*(c*(n-c)+B*n*q) := by
    exact hmajor.trans (Nat.mul_le_mul_left _ (hlost.trans (by
      change a+B*n*q≤c*(n-c)+B*n*q
      exact Nat.add_le_add_right (hpresent.trans hpres) _)))
  have hc3 : n≤3*c := by
    by_contra hh
    have hz : (2:ℤ)*(c:ℤ)≤((n-c:ℕ):ℤ) := by
      exact_mod_cast (show 2*c≤n-c by omega)
    have hprod := mul_nonneg (sub_nonneg.mpr hz)
      (sub_nonneg.mpr (show (c:ℤ)≤2*((n-c:ℕ):ℤ) by omega))
    have hboundZ : (9:ℤ)*(c:ℤ)*((n-c:ℕ):ℤ)≤2*(n:ℤ)*(n:ℤ) := by
      rw [←hsumZ]
      nlinarith [hprod]
    have hbound : 9*c*(n-c)≤2*n*n := by exact_mod_cast hboundZ
    nlinarith
  have hc3' : 3*c≤2*n := by
    by_contra hh
    have hz : (2:ℤ)*((n-c:ℕ):ℤ)≤(c:ℤ) := by
      exact_mod_cast (show 2*(n-c)≤c by omega)
    have hprod := mul_nonneg (sub_nonneg.mpr hz)
      (sub_nonneg.mpr (show ((n-c:ℕ):ℤ)≤2*(c:ℤ) by omega))
    have hboundZ : (9:ℤ)*(c:ℤ)*((n-c:ℕ):ℤ)≤2*(n:ℤ)*(n:ℤ) := by
      rw [←hsumZ]
      nlinarith [hprod]
    have hbound : 9*c*(n-c)≤2*n*n := by exact_mod_cast hboundZ
    nlinarith
  have hcard : (unitPresent n c F).card+(unitMissing n c F).card=c*(n-c) := by
    rw [←unitRect_card hcn.le]
    exact Finset.card_filter_add_card_filter_not (s:=unitRect n c) (fun p=>Icc p.1 p.2∈F)
  have hmissing : (unitMissing n c F).card≤B*n*q := by
    have hu : c*(n-c)≤upperCell n 1 := by omega
    change a≤(unitPresent n c F).card at hpresent
    omega
  exact ⟨c,hc,hcn,hc3,hc3',hmissing⟩

end SimonovitsSos
