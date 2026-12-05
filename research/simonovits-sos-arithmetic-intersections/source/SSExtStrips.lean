module
public import SSExtUnit

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def midWidth (B : ℕ) : ℕ := 64*(B+1)

def centralSafe (n : ℕ) : Finset ℕ := Icc (n/8) (n-n/8)

structure UnitRows (n c H : ℕ) (F : Finset (Finset ℕ)) where
  u : ℕ
  v : ℕ
  leftU : ℕ
  leftV : ℕ
  rightU : ℕ
  rightV : ℕ
  u_bounds : n/8≤u ∧ u≤c
  v_bounds : c+1≤v ∧ v≤n-n/8
  U_mem : Icc u v∈F
  left_bounds : n/8≤leftU ∧ leftU≤c ∧ c+1≤leftV ∧ leftV≤n-n/8
  left_short : leftV≤c+H*(n.sqrt+1)
  left_mem : Icc leftU leftV∈F
  right_bounds : n/8≤rightU ∧ rightU≤c ∧ c+1≤rightV ∧ rightV≤n-n/8
  right_short : c-H*(n.sqrt+1)≤rightU
  right_mem : Icc rightU rightV∈F

theorem large_rect_has_member {n c : ℕ} {F : Finset (Finset ℕ)}
    {Q : Finset (ℕ×ℕ)} (hQ : Q⊆unitRect n c)
    (hc : (unitMissing n c F).card<Q.card) :
    ∃ p∈Q,Icc p.1 p.2∈F := by
  by_contra hh
  push_neg at hh
  have hsub : Q⊆unitMissing n c F := by
    intro p hp
    exact mem_filter.mpr ⟨hQ hp,hh p hp⟩
  exact (not_le_of_gt hc) (card_le_card hsub)

/-- Three genuine unit rows. The broad row U permits superset replacement;
the two additional rows force central neighboring-site tickets. -/
theorem unit_strip_rows {n c B : ℕ} {F : Finset (Finset ℕ)}
    (hc : n≤3*c) (hc' : 3*c≤2*n)
    (hholes : (unitMissing n c F).card≤B*n*(n.sqrt+1))
    (hn : 1048576*(B+1)*(n.sqrt+1)≤n) :
    Nonempty (UnitRows n c (midWidth B) F) := by
  let q:=n.sqrt+1
  let H:=midWidth B
  let A:=Icc (n/8) (n/4)
  let Z:=Icc (n-n/4) (n-n/8)
  let X:=Icc (c+1) (c+H*q)
  let Y:=Icc (c-H*q) c
  have hnpos : 0<n := by nlinarith
  have hqpos : 0<q := by dsimp [q];omega
  have hnq : 0<n*q := Nat.mul_pos hnpos hqpos
  have hn8 : 1≤n/8 := by
    have h : 1048576≤n := by nlinarith [Nat.zero_le (B*n.sqrt)]
    omega
  have hHn : 16384*(H*q)≤n := by
    change 16384*(64*(B+1)*q)≤n
    simpa [q,←Nat.mul_assoc] using hn
  have hHq : 1≤H*q := by
    change 1≤(64*(B+1))*(n.sqrt+1)
    nlinarith [Nat.zero_le (B*n.sqrt)]
  have hA : n≤16*A.card := by
    simp only [A,Nat.card_Icc]
    omega
  have hZ : n≤16*Z.card := by
    simp only [Z,Nat.card_Icc]
    omega
  have hX : X.card=H*q := by
    simp only [X,Nat.card_Icc]
    omega
  have hY : H*q≤Y.card := by
    simp only [Y,Nat.card_Icc]
    have hcq : H*q≤c := by omega
    omega
  have hArect {a : ℕ} (ha : a∈A) : 1≤a ∧ a≤c := by
    have h := mem_Icc.mp ha
    omega
  have hZrect {b : ℕ} (hb : b∈Z) : c+1≤b ∧ b≤n := by
    have h := mem_Icc.mp hb
    omega
  have hXrect {b : ℕ} (hb : b∈X) : c+1≤b ∧ b≤n := by
    have h := mem_Icc.mp hb
    omega
  have hYrect {a : ℕ} (ha : a∈Y) : 1≤a ∧ a≤c := by
    have h := mem_Icc.mp ha
    omega
  have hQ0 : A.product Z⊆unitRect n c := by
    intro p hp
    exact mem_product.mpr ⟨mem_Icc.mpr (hArect (mem_product.mp hp).1),
      mem_Icc.mpr (hZrect (mem_product.mp hp).2)⟩
  have hQ1 : A.product X⊆unitRect n c := by
    intro p hp
    exact mem_product.mpr ⟨mem_Icc.mpr (hArect (mem_product.mp hp).1),
      mem_Icc.mpr (hXrect (mem_product.mp hp).2)⟩
  have hQ2 : Y.product Z⊆unitRect n c := by
    intro p hp
    exact mem_product.mpr ⟨mem_Icc.mpr (hYrect (mem_product.mp hp).1),
      mem_Icc.mpr (hZrect (mem_product.mp hp).2)⟩
  have hbig0 : (unitMissing n c F).card<(A.product Z).card := by
    change (unitMissing n c F).card<(A ×ˢ Z).card
    rw [Finset.card_product]
    have hprod := Nat.mul_le_mul hA hZ
    have hnl := Nat.mul_le_mul_right n hn
    change 1048576*(B+1)*q*n≤n*n at hnl
    change (unitMissing n c F).card≤B*n*q at hholes
    nlinarith
  have hbig1 : (unitMissing n c F).card<(A.product X).card := by
    change (unitMissing n c F).card<(A ×ˢ X).card
    rw [Finset.card_product,hX]
    have hprod := Nat.mul_le_mul_right (H*q) hA
    change (unitMissing n c F).card≤B*n*q at hholes
    have hH : H=64*(B+1) := rfl
    nlinarith
  have hbig2 : (unitMissing n c F).card<(Y.product Z).card := by
    change (unitMissing n c F).card<(Y ×ˢ Z).card
    rw [Finset.card_product]
    have hprod := Nat.mul_le_mul hY hZ
    change (unitMissing n c F).card≤B*n*q at hholes
    have hH : H=64*(B+1) := rfl
    nlinarith
  obtain ⟨p,hp,hmem⟩:=large_rect_has_member hQ0 hbig0
  obtain ⟨l,hl,hlmem⟩:=large_rect_has_member hQ1 hbig1
  obtain ⟨r,hr,hrmem⟩:=large_rect_has_member hQ2 hbig2
  have hpA := mem_Icc.mp (mem_product.mp hp).1
  have hpZ := mem_Icc.mp (mem_product.mp hp).2
  have hlA := mem_Icc.mp (mem_product.mp hl).1
  have hlX := mem_Icc.mp (mem_product.mp hl).2
  have hrY := mem_Icc.mp (mem_product.mp hr).1
  have hrZ := mem_Icc.mp (mem_product.mp hr).2
  exact ⟨⟨p.1,p.2,l.1,l.2,r.1,r.2,
    ⟨hpA.1,by omega⟩,⟨by omega,hpZ.2⟩,hmem,
    ⟨hlA.1,by omega,hlX.1,by omega⟩,hlX.2,hlmem,
    ⟨by omega,hrY.2,by omega,hrZ.2⟩,hrY.1,hrmem⟩⟩

end SimonovitsSos
