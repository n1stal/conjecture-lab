import EcclesCompressionCompat
import EcclesDefinitions
import Lean.Elab.Tactic.Omega

/-! Source-only actual bad-row counts and overlap construction. The only
edge-isoperimetric input is exposed as `EdgeBound`, to be discharged by
an independent direct colex extremality proof. No compilation yet. -/
set_option linter.unusedSectionVars false

namespace EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]
local instance (B : Family α) (A : Finset α) : Decidable (FullShadow B A) := Classical.propDecidable _

def inward (B : Family α) (A : Finset α) : Finset α :=
  A.filter (fun i=>A.erase i∈B)

def inwardEdges (B : Family α) : ℕ := ∑ A ∈ B, (inward B A).card

def missing (B : Family α) (A : Finset α) : Finset α :=
  A.filter (fun i=>A.erase i∉B)

def EdgeBound (α : Type*) [DecidableEq α] [Fintype α] : Prop :=
  ∀ B : Family α, inwardEdges B≤colexWeight B.card

private theorem one_missing {B : Family α} (hB : SimplyRooted B)
    {A : Finset α} (hA : A∈B) : (missing B A).card≤1 := by
  by_cases he : A.Nonempty
  · obtain ⟨r,hr⟩ := hB A hA he
    apply (Finset.card_le_card (show missing B A⊆{r} by
      intro i hi
      obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hi
      have hir : r=i := by
        by_contra h
        exact hm (hr.2 _ (Finset.erase_subset _ _) (Finset.mem_erase.mpr ⟨h,hr.1⟩))
      simp [hir])).trans
    simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp [missing]

theorem missing_split (B : Family α) (A : Finset α) :
    (missing B A).card+(inward B A).card=A.card := by
  have hu : missing B A ∪ inward B A=A := by
    ext i
    simp [missing,inward]
    by_cases h : A.erase i∈B <;> simp [h]
  have hd : Disjoint (missing B A) (inward B A) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [←Finset.card_union_of_disjoint hd,hu]

private theorem missing_empty_iff (B : Family α) (A : Finset α) :
    missing B A=∅ ↔ FullShadow B A := by
  constructor
  · intro h i hi
    by_contra hn
    have hmem : i∈missing B A := Finset.mem_filter.mpr ⟨hi,hn⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
    exact hn (h i hi)

private theorem missing_card_add_fullShadow {B : Family α}
    (hB : SimplyRooted B) {A : Finset α} (hA : A∈B) :
    (missing B A).card + (if FullShadow B A then 1 else 0)=1 := by
  classical
  by_cases h : FullShadow B A
  · simp [h,(missing_empty_iff B A).mpr h]
  · have hp : 0<(missing B A).card := by
      apply Finset.card_pos.mpr
      by_contra hn
      exact h ((missing_empty_iff B A).mp (Finset.not_nonempty_iff_eq_empty.mp hn))
    have hv := one_missing hB hA
    simp [h]
    omega

private theorem sum_indicator_card (B : Family α) (p : Finset α→Prop)
    [DecidablePred p] : (∑ A ∈ B, if p A then (1:ℕ) else 0)=(B.filter p).card := by
  rw [←Finset.sum_filter]
  simp

theorem full_shadow_deficit (B : Family α) (hB : SimplyRooted B)
    (hEdge : EdgeBound α) : ((fullShadowRows B).card:ℝ)≤delta B := by
  classical
  have hh : (∑ A ∈ B, (missing B A).card)+(fullShadowRows B).card=B.card := by
    rw [fullShadowRows,←sum_indicator_card,←Finset.sum_add_distrib]
    calc
      _ = ∑ A ∈ B,(1:ℕ) := Finset.sum_congr rfl (fun _ h=>missing_card_add_fullShadow hB h)
      _ = B.card := by simp
  have he : (∑ A ∈ B,(missing B A).card)+inwardEdges B=weight B := by
    rw [inwardEdges,weight,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun A _=>missing_split B A)
  have hb : weight B+(fullShadowRows B).card≤colexWeight B.card+B.card := by
    have hco := hEdge B
    omega
  have hR : (weight B:ℝ)+(fullShadowRows B).card≤(colexWeight B.card:ℝ)+B.card := by
    simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr hb
  exact le_sub_iff_add_le.mpr (by simpa [add_comm] using hR)

def fixedRows (B : Family α) (l : List α) : Family α :=
  B.filter (fun A=>downTracked B l A=A)

def badRows (B : Family α) (l : List α) : Family α :=
  fullShadowRows B ∪ fixedRows B l

private theorem per_row_loss {B : Family α} (hB : SimplyRooted B)
    (l : List α) {A : Finset α} (hA : A∈B) :
    (downTracked B l A).card+(if downTracked B l A=A then 0 else 1)=A.card := by
  by_cases hf : downTracked B l A=A
  · simp [hf]
  · obtain ⟨i,hi,hh⟩ := (changed_one_cone hB l hA hf).1
    rw [ite_eq_right hf,hh]
    exact Finset.card_erase_add_one hi

theorem compression_weight_identity {B : Family α} (hB : SimplyRooted B)
    (l : List α) : weight B+(fixedRows B l).card=weight (downImage B l)+B.card := by
  classical
  have hsum : (∑ A ∈ B,(downTracked B l A).card)=weight (downImage B l) := by
    unfold weight downImage
    rw [Finset.sum_image (fun A hA C hC he=>downTracked_injOn B l hA hC he)]
  have hstep : (∑ A ∈ B,(downTracked B l A).card)+
      (∑ A ∈ B, if downTracked B l A=A then (0:ℕ) else 1)=weight B := by
    rw [←Finset.sum_add_distrib,weight]
    exact Finset.sum_congr rfl (fun _ h=>per_row_loss hB l h)
  have hfix : (∑ A ∈ B,if downTracked B l A=A then (0:ℕ) else 1)+
      (fixedRows B l).card=B.card := by
    rw [fixedRows,←sum_indicator_card,←Finset.sum_add_distrib]
    calc
      _ = ∑ A ∈ B,(1:ℕ) := Finset.sum_congr rfl (fun A _=>by split <;> simp_all)
      _ = B.card := by simp
  omega

private theorem lower_all_inward {D : Family α} (hD : IsLower D) : inwardEdges D=weight D := by
  unfold inwardEdges weight
  apply Finset.sum_congr rfl
  intro A hA
  rw [show inward D A=A by
    ext i
    exact ⟨fun h=>(Finset.mem_filter.mp h).1,
      fun hi=>Finset.mem_filter.mpr ⟨hi,hD A hA _ (Finset.erase_subset _ _)⟩⟩]

theorem fixed_deficit {B : Family α} (hB : SimplyRooted B)
    (hEdge : EdgeBound α) (l : List α) (hall : ∀ i : α, i∈l) :
    ((fixedRows B l).card:ℝ)≤delta B := by
  have hD := final_downset B l hall
  have hh := hEdge (downImage B l)
  rw [lower_all_inward hD,downImage_card] at hh
  have hi := compression_weight_identity hB l
  have hn : weight B+(fixedRows B l).card≤colexWeight B.card+B.card := by omega
  have hr : (weight B:ℝ)+(fixedRows B l).card≤(colexWeight B.card:ℝ)+B.card := by
    simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr hn
  exact le_sub_iff_add_le.mpr (by simpa [add_comm] using hr)

theorem bad_deficit {B : Family α} (hB : SimplyRooted B) (hEdge : EdgeBound α)
    (l : List α) (hall : ∀ i : α, i∈l) : ((badRows B l).card:ℝ)≤2*delta B := by
  have h1 := full_shadow_deficit B hB hEdge
  have h2 := fixed_deficit hB hEdge l hall
  have hn := Finset.card_union_le (fullShadowRows B) (fixedRows B l)
  have hr : ((badRows B l).card:ℝ)≤(fullShadowRows B).card+(fixedRows B l).card := by
    unfold badRows
    simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr hn
  simpa only [two_mul] using hr.trans (add_le_add h1 h2)

private theorem good_of_not_bad {B : Family α} {l : List α} {A : Finset α}
    (hA : A∈B) (hn : A∉badRows B l) : GoodRow B l A := by
  classical
  refine ⟨?_,?_⟩
  · intro h
    exact hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA,h⟩))
  · intro h
    exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA,h⟩))

/-- Every compressed overlap is the image of a bad row in at least one
of the two subfamilies. The 4Δ bound is convenient, deliberately weaker
than Eccles's sharper 3Δ interface. -/
theorem compressed_overlap {B C E : Family α} (hB : SimplyRooted B)
    (hC : SimplyRooted C) (hE : SimplyRooted E) (hc : C⊆B) (he : E⊆B)
    (hCommon : ∀ A∈C, A∈E→FullShadow B A)
    (hEdge : EdgeBound α) (l : List α) (hall : ∀i : α, i∈l) :
    (((downImage C l) ∩ (downImage E l)).card:ℝ)≤4*delta B := by
  classical
  let bad := badRows B l
  let V := bad.image (downTracked C l)
  let W := bad.image (downTracked E l)
  have hs : (downImage C l)∩(downImage E l)⊆V∪W := by
    intro X hx
    obtain ⟨A,hA,hAX⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    obtain ⟨Z,hZ,hZX⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    by_cases hAb : A∈bad
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A,hAb,hAX⟩)
    by_cases hZb : Z∈bad
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Z,hZb,hZX⟩)
    have h1 := good_of_not_bad (hc hA) hAb
    have h2 := good_of_not_bad (he hZ) hZb
    have hh : downTracked B l A=downTracked B l Z := by
      rw [←good_compatibility hB hC hc l hA h1,
        ←good_compatibility hB hE he l hZ h2,hAX,hZX]
    have heq := downTracked_injOn B l (hc hA) (he hZ) hh
    exact (h1.1 (hCommon A hA (heq.symm ▸ hZ))).elim
  have hn : ((downImage C l)∩(downImage E l)).card≤bad.card+bad.card :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le V W).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have hr : (((downImage C l)∩(downImage E l)).card:ℝ)≤2*(bad.card:ℝ) := by
    simpa only [Nat.cast_add,two_mul] using (Nat.cast_le (α:=ℝ)).mpr hn
  have hb := bad_deficit hB hEdge l hall
  change (bad.card:ℝ)≤2*delta B at hb
  calc
    _ ≤ 2*(bad.card:ℝ) := hr
    _ ≤ 2*(2*delta B) := mul_le_mul_of_nonneg_left hb (by exact zero_le_two)
    _ = 4*delta B := by
      rw [←mul_assoc]
      have hfour : (2:ℝ)*2=4 := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using
          congrArg (fun n:ℕ=>(n:ℝ)) (show 2*2=4 by decide)
      rw [hfour]

#print axioms full_shadow_deficit
#print axioms compression_weight_identity
#print axioms compressed_overlap
end
end EcclesDimensionFree
