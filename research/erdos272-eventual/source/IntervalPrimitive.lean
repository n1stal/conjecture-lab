/- Actual interval-cell counting
   replacing the prior dummy-token matching by a sharp defect-one budget. -/
module
public import ArithmeticBudget

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

noncomputable def primitivePool (C : Finset ProgressionCell) (L R : ℕ) : Finset (ℤ×ℤ) := by
  classical
  exact ((Icc (-(L:ℤ)) (R:ℤ)).product (Icc (-(L:ℤ)) (R:ℤ))).filter
    (fun q => ∃ p∈C, PrimitiveBadPair p q)

lemma primitivePool_mem_iff {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C, p.val.1≤L ∧ p.val.2≤R) {q : ℤ×ℤ} :
    q ∈ primitivePool C L R ↔ ∃ p∈C, PrimitiveBadPair p q := by
  classical
  unfold primitivePool
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨p,hp,hq⟩
    have hcoords := primitive_pair_coordinates hq
    have hL : (-(L:ℤ)) ≤ -(p.val.1:ℤ) := by
      exact neg_le_neg (by exact_mod_cast (hb p hp).1)
    have hR : (p.val.2:ℤ) ≤ (R:ℤ) := by exact_mod_cast (hb p hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,p,hp,hq⟩
    · exact Finset.mem_Icc.mpr ⟨hL.trans (Finset.mem_Icc.mp hcoords.1).1,
        (Finset.mem_Icc.mp hcoords.1).2.trans hR⟩
    · exact Finset.mem_Icc.mpr ⟨hL.trans (Finset.mem_Icc.mp hcoords.2).1,
        (Finset.mem_Icc.mp hcoords.2).2.trans hR⟩

/-- Counting lemma shared by sharp defect and positive quadratic reserve. -/
theorem primitive_line_accounting {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R)
    (hL : ∃ p∈C,p.val.1=L) (hR : ∃ p∈C,p.val.2=R) :
    C.card+(axisPairs L).card+(axisPairs R).card ≤
      (primitivePool C L R).card+(noncoprimeRect L R).card+(L-2)+(R-2) := by
  classical
  let G := C.filter (fun p=>p.val.1.Coprime p.val.2)
  let M := C.filter (fun p=>0<p.val.1 ∧ 0<p.val.2 ∧ ¬p.val.1.Coprime p.val.2)
  let X := C.filter (fun p=>p.val.2=0)
  let Y := C.filter (fun p=>p.val.1=0)
  have hcover : C ⊆ G∪M∪X∪Y := by
    intro p hp
    by_cases h1 : p.val.1=0
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,h1⟩))
    by_cases h2 : p.val.2=0
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp,h2⟩))))
    by_cases hc : p.val.1.Coprime p.val.2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp,hc⟩))))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,by omega,by omega,hc⟩))))))
  have hC : C.card ≤ G.card+M.card+X.card+Y.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (G∪M∪X) Y
    have h3 := Finset.card_union_le (G∪M) X
    have h4 := Finset.card_union_le G M
    omega
  have hM : M.card ≤ (noncoprimeRect L R).card := by
    apply Finset.card_le_card_of_injOn (fun p : ProgressionCell => p.val)
    · intro p hp
      obtain ⟨hpC,hpl,hpr,hcop⟩ := Finset.mem_filter.mp hp
      change p.val ∈ noncoprimeRect L R
      exact mem_noncoprimeRect.mpr ⟨⟨Nat.succ_le_of_lt hpl,(hb p hpC).1⟩,
        ⟨Nat.succ_le_of_lt hpr,(hb p hpC).2⟩,hcop⟩
    · intro p hp q hq heq
      exact Subtype.ext heq
  have hX : X.card ≤ L-2 := by
    have hi : X.card ≤ (Icc 3 L).card := by
      apply Finset.card_le_card_of_injOn (fun p : ProgressionCell => p.val.1)
      · intro p hp
        obtain ⟨hpC,hz⟩ := Finset.mem_filter.mp hp
        change p.val.1 ∈ Icc 3 L
        exact Finset.mem_Icc.mpr ⟨by have h := p.property; omega,(hb p hpC).1⟩
      · intro p hp q hq heq
        change p.val.1=q.val.1 at heq
        apply Subtype.ext
        have h1 : p.val.2=0 := (Finset.mem_filter.mp hp).2
        have h2 : q.val.2=0 := (Finset.mem_filter.mp hq).2
        exact Prod.ext heq (h1.trans h2.symm)
    rw [Nat.card_Icc] at hi
    omega
  have hY : Y.card ≤ R-2 := by
    have hi : Y.card ≤ (Icc 3 R).card := by
      apply Finset.card_le_card_of_injOn (fun p : ProgressionCell => p.val.2)
      · intro p hp
        obtain ⟨hpC,hz⟩ := Finset.mem_filter.mp hp
        change p.val.2 ∈ Icc 3 R
        exact Finset.mem_Icc.mpr ⟨by have h := p.property; omega,(hb p hpC).2⟩
      · intro p hp q hq heq
        change p.val.2=q.val.2 at heq
        apply Subtype.ext
        have h1 : p.val.1=0 := (Finset.mem_filter.mp hp).2
        have h2 : q.val.1=0 := (Finset.mem_filter.mp hq).2
        exact Prod.ext (h1.trans h2.symm) heq
    rw [Nat.card_Icc] at hi
    omega
  let Pm := G.image (fun p => (-(p.val.1:ℤ),(p.val.2:ℤ)))
  let Pl := (axisPairs L).image (fun q => (-(q.2:ℤ),-(q.1:ℤ)))
  let Pr := (axisPairs R).image (fun q => ((q.1:ℤ),(q.2:ℤ)))
  have hQm : Pm ⊆ primitivePool C L R := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpC,hcop⟩ := Finset.mem_filter.mp hp
    exact (primitivePool_mem_iff hb).mpr ⟨p,hpC,primitiveBadPair_mixed hcop⟩
  have hQl : Pl ⊆ primitivePool C L R := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨s,hs,hsl⟩ := hL
    have hp' : p ∈ axisPairs s.val.1 := by simpa only [hsl] using hp
    exact (primitivePool_mem_iff hb).mpr ⟨s,hs,primitiveBadPair_negative hp'⟩
  have hQr : Pr ⊆ primitivePool C L R := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨s,hs,hsr⟩ := hR
    have hp' : p ∈ axisPairs s.val.2 := by simpa only [hsr] using hp
    exact (primitivePool_mem_iff hb).mpr ⟨s,hs,primitiveBadPair_positive hp'⟩
  have hPm : Pm.card=G.card := by
    apply Finset.card_image_of_injective
    intro p q heq
    apply Subtype.ext
    have ha : -(p.val.1:ℤ)=-(q.val.1:ℤ) := congrArg Prod.fst heq
    have hb' : (p.val.2:ℤ)=(q.val.2:ℤ) := congrArg Prod.snd heq
    exact Prod.ext (by omega) (by omega)
  have hPl : Pl.card=(axisPairs L).card := by
    apply Finset.card_image_of_injective
    intro p q heq
    have ha : -(p.1:ℤ)=-(q.1:ℤ) := congrArg Prod.snd heq
    have hb' : -(p.2:ℤ)=-(q.2:ℤ) := congrArg Prod.fst heq
    exact Prod.ext (by omega) (by omega)
  have hPr : Pr.card=(axisPairs R).card := by
    apply Finset.card_image_of_injective
    intro p q heq
    have ha : (p.1:ℤ)=(q.1:ℤ) := congrArg Prod.fst heq
    have hb' : (p.2:ℤ)=(q.2:ℤ) := congrArg Prod.snd heq
    exact Prod.ext (by omega) (by omega)
  have hsignM : ∀ q∈Pm,q.1<0 ∧ 0<q.2 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hpos := coprime_cell_positive (p:=p) (Finset.mem_filter.mp hp).2
    omega
  have hsignL : ∀ q∈Pl,q.1<0 ∧ q.2<0 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hh := mem_axisPairs.mp hp
    omega
  have hsignR : ∀ q∈Pr,0<q.1 ∧ 0<q.2 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hh := mem_axisPairs.mp hp
    omega
  have hml : Disjoint Pm Pl := by
    rw [Finset.disjoint_left]
    intro q hm hl
    have h1 := hsignM q hm
    have h2 := hsignL q hl
    omega
  have hmlr : Disjoint (Pm∪Pl) Pr := by
    rw [Finset.disjoint_left]
    intro q hq hr
    have hR := hsignR q hr
    rcases Finset.mem_union.mp hq with hm | hl
    · have := hsignM q hm; omega
    · have := hsignL q hl; omega
  have hpool : G.card+(axisPairs L).card+(axisPairs R).card ≤ (primitivePool C L R).card := by
    have hsub : Pm∪Pl∪Pr ⊆ primitivePool C L R := Finset.union_subset (Finset.union_subset hQm hQl) hQr
    have hh := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hmlr,Finset.card_union_of_disjoint hml,hPm,hPl,hPr] at hh
    exact hh
  omega

/-- Sharp defect-one result for two-sided windows. One-sided windows are
    handled by the explicit endpoint/axis injection in the manuscript. -/
theorem primitive_two_sided_defect_one {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R)
    (hL : ∃ p∈C,p.val.1=L) (hR : ∃ p∈C,p.val.2=R)
    (hL2 : 2≤L) (hR2 : 2≤R) :
    C.card ≤ (primitivePool C L R).card+1 := by
  have hacc := primitive_line_accounting hb hL hR
  have hl := card_axisPairs_add_two hL2
  have hr := card_axisPairs_add_two hR2
  have hrect := rect_defect_one L R
  omega


/-- Explicit injection if the right coordinate is at most one. -/
theorem primitive_right_thin {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R) (hR : R≤1) :
    C.card ≤ (primitivePool C L R).card := by
  classical
  let f : ProgressionCell → ℤ×ℤ := fun p =>
    if p.val.2=0 then (-(p.val.1:ℤ),-1) else (-(p.val.1:ℤ),(p.val.2:ℤ))
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have hr : p.val.2≤1 := (hb p hp).2.trans hR
    by_cases hz : p.val.2=0
    · have hl : 3≤p.val.1 := by have := p.property; omega
      have hAxis : (1,p.val.1) ∈ axisPairs p.val.1 :=
        mem_axisPairs.mpr ⟨by omega,by omega,hl,le_rfl,by simp⟩
      exact (primitivePool_mem_iff hb).mpr ⟨p,hp,by
        simpa only [f,if_pos hz,Int.natCast_one] using primitiveBadPair_negative hAxis⟩
    · have h1 : p.val.2=1 := by omega
      have hc : p.val.1.Coprime p.val.2 := by simp [h1]
      exact (primitivePool_mem_iff hb).mpr ⟨p,hp,by
        simpa only [f,if_neg hz] using primitiveBadPair_mixed hc⟩
  · intro p hp q hq heq
    have hpR : p.val.2≤1 := (hb p hp).2.trans hR
    have hqR : q.val.2≤1 := (hb q hq).2.trans hR
    apply Subtype.ext
    have hpq1 := congrArg Prod.fst heq
    have hpq2 := congrArg Prod.snd heq
    by_cases hp0 : p.val.2=0 <;> by_cases hq0 : q.val.2=0
    · simp only [f,if_pos hp0,if_pos hq0] at hpq1 hpq2
      exact Prod.ext (by omega) (by omega)
    · simp only [f,if_pos hp0,if_neg hq0] at hpq2
      omega
    · simp only [f,if_neg hp0,if_pos hq0] at hpq2
      omega
    · simp only [f,if_neg hp0,if_neg hq0] at hpq1 hpq2
      exact Prod.ext (by omega) (by omega)

/-- Reflected explicit injection if the left coordinate is at most one. -/
theorem primitive_left_thin {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R) (hL : L≤1) :
    C.card ≤ (primitivePool C L R).card := by
  classical
  let f : ProgressionCell → ℤ×ℤ := fun p =>
    if p.val.1=0 then (1,(p.val.2:ℤ)) else (-(p.val.1:ℤ),(p.val.2:ℤ))
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have hl : p.val.1≤1 := (hb p hp).1.trans hL
    by_cases hz : p.val.1=0
    · have hr : 3≤p.val.2 := by have := p.property; omega
      have hAxis : (1,p.val.2) ∈ axisPairs p.val.2 :=
        mem_axisPairs.mpr ⟨by omega,by omega,hr,le_rfl,by simp⟩
      exact (primitivePool_mem_iff hb).mpr ⟨p,hp,by
        simpa only [f,if_pos hz,Int.natCast_one] using primitiveBadPair_positive hAxis⟩
    · have h1 : p.val.1=1 := by omega
      have hc : p.val.1.Coprime p.val.2 := by simp [h1]
      exact (primitivePool_mem_iff hb).mpr ⟨p,hp,by
        simpa only [f,if_neg hz] using primitiveBadPair_mixed hc⟩
  · intro p hp q hq heq
    have hpL : p.val.1≤1 := (hb p hp).1.trans hL
    have hqL : q.val.1≤1 := (hb q hq).1.trans hL
    apply Subtype.ext
    have hpq1 := congrArg Prod.fst heq
    have hpq2 := congrArg Prod.snd heq
    by_cases hp0 : p.val.1=0 <;> by_cases hq0 : q.val.1=0
    · simp only [f,if_pos hp0,if_pos hq0] at hpq1 hpq2
      exact Prod.ext (by omega) (by omega)
    · simp only [f,if_pos hp0,if_neg hq0] at hpq1
      omega
    · simp only [f,if_neg hp0,if_pos hq0] at hpq1
      omega
    · simp only [f,if_neg hp0,if_neg hq0] at hpq1 hpq2
      exact Prod.ext (by omega) (by omega)

/-- All windows, nonempty cell family; actual defect is at most one and
    vanishes in thin windows. -/
theorem primitive_defect_one {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R)
    (hL : ∃ p∈C,p.val.1=L) (hR : ∃ p∈C,p.val.2=R) :
    C.card ≤ (primitivePool C L R).card + (if 2≤L ∧ 2≤R then 1 else 0) := by
  by_cases h : 2≤L ∧ 2≤R
  · simpa only [if_pos h] using primitive_two_sided_defect_one hb hL hR h.1 h.2
  · rw [if_neg h,add_zero]
    by_cases hl : L≤1
    · exact primitive_left_thin hb hl
    · exact primitive_right_thin hb (by omega)

lemma axisPairs_card_add_two_ge (n : ℕ) : summatoryTotient n ≤ (axisPairs n).card+2 := by
  by_cases hn : 2≤n
  · exact (card_axisPairs_add_two hn).symm.le
  · have hn' : n≤1 := by omega
    interval_cases n <;> decide

/-- Real quadratic surplus for arbitrary nonempty interval family. -/
theorem primitive_quadratic_reserve {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R)
    (hL : ∃ p∈C,p.val.1=L) (hR : ∃ p∈C,p.val.2=R) :
    ((primitivePool C L R).card : ℝ)-(C.card:ℝ) ≥
      ((L:ℝ)^2+(R:ℝ)^2)/72-(L:ℝ)-(R:ℝ)-5 := by
  have hacc := primitive_line_accounting hb hL hR
  have hacc' : C.card+(axisPairs L).card+(axisPairs R).card ≤
      (primitivePool C L R).card+(noncoprimeRect L R).card+L+R := by omega
  have hres := rect_quadratic_reserve L R
  have haccR : (C.card:ℝ)+(axisPairs L).card+(axisPairs R).card ≤
      (primitivePool C L R).card+(noncoprimeRect L R).card+L+R := by exact_mod_cast hacc'
  have hL' : (summatoryTotient L:ℝ) ≤ (axisPairs L).card+2 := by exact_mod_cast axisPairs_card_add_two_ge L
  have hR' : (summatoryTotient R:ℝ) ≤ (axisPairs R).card+2 := by exact_mod_cast axisPairs_card_add_two_ge R
  linarith only [haccR,hL',hR',hres]

end Erdos272Eventual
