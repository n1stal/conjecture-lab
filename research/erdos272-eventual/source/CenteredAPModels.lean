/- Lifts the sharp primitive count
   to actual centered AP members of the formal-conjectures family. -/
module
public import IntervalPrimitive
public import CenteredBudget

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

/-- One actual arithmetic progression model for each large AP member. -/
structure APModels (n c : ℕ) (F : Finset (Finset ℕ)) where
  step : {S // S∈F} → ℕ
  cell : {S // S∈F} → ProgressionCell
  step_pos : ∀ S, 0<step S
  step_le : ∀ S, step S≤n
  model : ∀ S, IsCenteredModel c (step S) (cell S) S.val

noncomputable def makeAPModels {n c : ℕ} {F : Finset (Finset ℕ)}
    (hsub : ∀ S∈F,S⊆Icc 1 n)
    (hAP : ∀ S∈F,∃ k : ℕ∞,(S:Set ℕ).IsAPOfLength k)
    (hcard : ∀ S∈F,4≤S.card) (hc : ∀ S∈F,c∈S) : APModels n c F := by
  classical
  have hex : ∀ S : {S // S∈F}, ∃ d : ℕ, 0<d ∧ d≤n ∧
      ∃ p : ProgressionCell, IsCenteredModel c d p S.val := by
    intro S
    obtain ⟨k,hk⟩ := hAP S.val S.property
    exact exists_centered_model_bounded (hsub S.val S.property) hk
      (hcard S.val S.property) (hc S.val S.property)
  choose d hd hdn p hp using hex
  exact ⟨d,p,hd,hdn,hp⟩

namespace APModels
variable {n c : ℕ} {F : Finset (Finset ℕ)}
variable (M : APModels n c F)

noncomputable def lineMembers (d : ℕ) : Finset {S // S∈F} := by
  classical
  exact Finset.univ.filter (fun S=>M.step S=d)

noncomputable def cells (d : ℕ) : Finset ProgressionCell := by
  classical
  exact (M.lineMembers d).image M.cell

noncomputable def leftMax (d : ℕ) : ℕ := (M.cells d).sup (fun p=>p.val.1)
noncomputable def rightMax (d : ℕ) : ℕ := (M.cells d).sup (fun p=>p.val.2)
noncomputable def pool (d : ℕ) : Finset (ℤ×ℤ) :=
  primitivePool (M.cells d) (M.leftMax d) (M.rightMax d)

noncomputable def linePairs (d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (M.pool d).image (fun q=>({(liftPair c d q).1,(liftPair c d q).2} : Finset ℕ))

lemma cell_bounds (d : ℕ) : ∀ p∈M.cells d,p.val.1≤M.leftMax d ∧ p.val.2≤M.rightMax d := by
  intro p hp
  exact ⟨Finset.le_sup (f:=fun p=>p.val.1) hp,Finset.le_sup (f:=fun p=>p.val.2) hp⟩

lemma cell_attains_left {d : ℕ} (hne : (M.cells d).Nonempty) :
    ∃ p∈M.cells d,p.val.1=M.leftMax d := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup (M.cells d) hne (fun p=>p.val.1)
  exact ⟨p,hp,he.symm⟩

lemma cell_attains_right {d : ℕ} (hne : (M.cells d).Nonempty) :
    ∃ p∈M.cells d,p.val.2=M.rightMax d := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup (M.cells d) hne (fun p=>p.val.2)
  exact ⟨p,hp,he.symm⟩

lemma mem_cells_iff {d : ℕ} {p : ProgressionCell} :
    p∈M.cells d ↔ ∃ S : {S // S∈F},M.step S=d ∧ M.cell S=p := by
  classical
  unfold cells lineMembers
  simp

lemma cells_card (d : ℕ) : (M.cells d).card=(M.lineMembers d).card := by
  classical
  unfold cells
  apply Finset.card_image_of_injOn
  intro S hS T hT heq
  apply Subtype.ext
  have hsd : M.step S=d := (Finset.mem_filter.mp hS).2
  have htd : M.step T=d := (Finset.mem_filter.mp hT).2
  have hsm : IsCenteredModel c d (M.cell S) S.val := by simpa only [hsd] using M.model S
  have htm : IsCenteredModel c d (M.cell S) T.val := by simpa only [htd,←heq] using M.model T
  exact centered_model_determines_set hsm htm

lemma pool_witness {d : ℕ} {q : ℤ×ℤ} (hq : q∈M.pool d) :
    ∃ S : {S // S∈F}, M.step S=d ∧ PrimitiveBadPair (M.cell S) q := by
  classical
  obtain ⟨p,hp,hpq⟩ := (primitivePool_mem_iff (M.cell_bounds d)).mp hq
  obtain ⟨S,hd,heq⟩ := M.mem_cells_iff.mp hp
  exact ⟨S,hd,by simpa only [heq] using hpq⟩

lemma lift_spec {d : ℕ} {q : ℤ×ℤ} (hq : q∈M.pool d) :
    ∃ S : {S // S∈F}, NaturalMatchedPair c d S.val (liftPair c d q) := by
  obtain ⟨S,hd,hp⟩ := M.pool_witness hq
  have hdpos : 0<d := hd ▸ M.step_pos S
  have hm : IsCenteredModel c d (M.cell S) S.val := by simpa only [hd] using M.model S
  exact ⟨S,liftPair_spec hdpos hm hp⟩

lemma linePairs_card (d : ℕ) : (M.linePairs d).card=(M.pool d).card := by
  classical
  unfold linePairs
  apply Finset.card_image_of_injOn
  intro q hq r hr heq
  obtain ⟨S,hd,hpq⟩ := M.pool_witness hq
  obtain ⟨T,he,hpr⟩ := M.pool_witness hr
  have hpos : 0<d := hd ▸ M.step_pos S
  have hS : IsCenteredModel c d (M.cell S) S.val := by simpa only [hd] using M.model S
  have hT : IsCenteredModel c d (M.cell T) T.val := by simpa only [he] using M.model T
  have hq' := liftPair_spec hpos hS hpq
  have hr' := liftPair_spec hpos hT hpr
  have hsort := sorted_pair_finset_injective hq'.2.2.1 hr'.2.2.1 heq
  exact liftPair_injective_on_models hpos hS hT hpq hpr (by simpa only [Prod.eta] using hsort)

lemma linePair_spec {d : ℕ} {Q : Finset ℕ} (hQ : Q∈M.linePairs d) :
    ∃ S∈F,∃ q : ℕ×ℕ, Q={q.1,q.2} ∧ NaturalMatchedPair c d S q := by
  classical
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨S,hS⟩ := M.lift_spec hq
  exact ⟨S.val,S.property,liftPair c d q,rfl,hS⟩

lemma linePairs_sub_linkPairs (hsub : ∀ S∈F,S⊆Icc 1 n) (d : ℕ) :
    M.linePairs d ⊆ linkPairs n c := by
  intro Q hQ
  obtain ⟨S,hS,q,rfl,hq⟩ := M.linePair_spec hQ
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,by simp [hq.2.2.1.ne]⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact Finset.mem_erase.mpr ⟨hq.2.2.2.1,hsub S hS hq.1⟩
  · exact Finset.mem_erase.mpr ⟨hq.2.2.2.2.1,hsub S hS hq.2.1⟩

lemma linePairs_disjoint {d e : ℕ} (hne : d≠e) : Disjoint (M.linePairs d) (M.linePairs e) := by
  rw [Finset.disjoint_left]
  intro Q hd he
  obtain ⟨S,hS,q,hqQ,hq⟩ := M.linePair_spec hd
  obtain ⟨T,hT,r,hrQ,hr⟩ := M.linePair_spec he
  have hsort := sorted_pair_finset_injective hq.2.2.1 hr.2.2.1 (hqQ.symm.trans hrQ)
  have hgd := hq.2.2.2.2.2.1
  have hge := hr.2.2.2.2.2.1
  apply hne
  change q=r at hsort
  subst r
  exact hgd.symm.trans hge

lemma maxima_sharp (hsub : ∀ S∈F,S⊆Icc 1 n) {d : ℕ} (hd : 0<d) :
    M.leftMax d≤(c-1)/d ∧ M.rightMax d≤(n-c)/d := by
  classical
  constructor
  · unfold leftMax
    apply Finset.sup_le
    intro p hp
    obtain ⟨S,hSd,hpS⟩ := M.mem_cells_iff.mp hp
    have hm : IsCenteredModel c d p S.val := by simpa only [hSd,hpS] using M.model S
    exact (centered_model_sharp_bounds hd hm (hsub S.val S.property)).1
  · unfold rightMax
    apply Finset.sup_le
    intro p hp
    obtain ⟨S,hSd,hpS⟩ := M.mem_cells_iff.mp hp
    have hm : IsCenteredModel c d p S.val := by simpa only [hSd,hpS] using M.model S
    exact (centered_model_sharp_bounds hd hm (hsub S.val S.property)).2

lemma line_defect (d : ℕ) : (M.lineMembers d).card ≤ (M.linePairs d).card+
    (if 2≤M.leftMax d ∧ 2≤M.rightMax d then 1 else 0) := by
  rw [←M.cells_card d,M.linePairs_card d]
  by_cases hne : (M.cells d).Nonempty
  · exact primitive_defect_one (M.cell_bounds d) (M.cell_attains_left hne) (M.cell_attains_right hne)
  · have he : M.cells d=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he,Finset.card_empty]
    omega

lemma line_quadratic_reserve {d : ℕ} (hne : (M.cells d).Nonempty) :
    ((M.linePairs d).card:ℝ)-((M.lineMembers d).card:ℝ) ≥
      ((M.leftMax d:ℝ)^2+(M.rightMax d:ℝ)^2)/72-M.leftMax d-M.rightMax d-5 := by
  rw [←M.cells_card d,M.linePairs_card d]
  exact primitive_quadratic_reserve (M.cell_bounds d) (M.cell_attains_left hne) (M.cell_attains_right hne)


noncomputable def defect (d : ℕ) : ℕ := if 2≤M.leftMax d ∧ 2≤M.rightMax d then 1 else 0

noncomputable def totalPairs : Finset (Finset ℕ) := (Icc 1 n).biUnion M.linePairs

def centerDefect (n c : ℕ) : ℕ := min (c-1) (n-c)/2

lemma totalPairs_card : (M.totalPairs).card = ∑ d∈Icc 1 n,(M.linePairs d).card := by
  classical
  unfold totalPairs
  apply Finset.card_biUnion
  intro d hd e he hne
  exact M.linePairs_disjoint hne

lemma lineMembers_sum_card : (∑ d∈Icc 1 n,(M.lineMembers d).card)=F.card := by
  classical
  have hmaps : Set.MapsTo M.step (↑(Finset.univ : Finset {S // S∈F}) : Set _) (↑(Icc 1 n) : Set ℕ) := by
    intro S hS
    exact Finset.mem_Icc.mpr ⟨M.step_pos S,M.step_le S⟩
  have hh := Finset.card_eq_sum_card_fiberwise hmaps
  simpa only [lineMembers,Finset.card_univ,Fintype.card_coe] using hh.symm

lemma defect_sum_le (hsub : ∀ S∈F,S⊆Icc 1 n) :
    (∑ d∈Icc 1 n,M.defect d)≤centerDefect n c := by
  classical
  have hsubD : (Icc 1 n).filter (fun d=>2≤M.leftMax d ∧ 2≤M.rightMax d) ⊆
      Icc 1 (centerDefect n c) := by
    intro d hd
    obtain ⟨hdI,h2⟩ := Finset.mem_filter.mp hd
    have hdpos := (Finset.mem_Icc.mp hdI).1
    have hm := M.maxima_sharp hsub hdpos
    have h1 := (Nat.le_div_iff_mul_le hdpos).mp (h2.1.trans hm.1)
    have h2' := (Nat.le_div_iff_mul_le hdpos).mp (h2.2.trans hm.2)
    refine Finset.mem_Icc.mpr ⟨hdpos,?_⟩
    unfold centerDefect
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    omega
  have hh := Finset.card_le_card hsubD
  have hsum : (∑ d∈Icc 1 n,M.defect d)=
      ((Icc 1 n).filter (fun d=>2≤M.leftMax d ∧ 2≤M.rightMax d)).card := by
    unfold defect
    exact Finset.sum_boole _ _
  rw [hsum]
  simpa using hh

lemma totalPairs_sub (hsub : ∀ S∈F,S⊆Icc 1 n) : M.totalPairs⊆linkPairs n c := by
  intro Q hQ
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hQ
  exact M.linePairs_sub_linkPairs hsub d hd

lemma totalPair_spec {Q : Finset ℕ} (hQ : Q∈M.totalPairs) :
    ∃ d,∃ S∈F,∃ q : ℕ×ℕ,Q={q.1,q.2} ∧ NaturalMatchedPair c d S q := by
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hQ
  obtain ⟨S,hS,q,hQ,hq⟩ := M.linePair_spec hd
  exact ⟨d,S,hS,q,hQ,hq⟩

lemma total_defect_bound (hsub : ∀ S∈F,S⊆Icc 1 n) :
    F.card ≤ (M.totalPairs).card+centerDefect n c := by
  have hline : ∑ d∈Icc 1 n,(M.lineMembers d).card ≤
      ∑ d∈Icc 1 n,((M.linePairs d).card+M.defect d) :=
    Finset.sum_le_sum (fun d _=>M.line_defect d)
  rw [Finset.sum_add_distrib,M.lineMembers_sum_card,←M.totalPairs_card] at hline
  exact hline.trans (Nat.add_le_add_left (M.defect_sum_le hsub) _)

end APModels

/-- Actual centered upper bound with the exact center-specific defect.
This theorem depends only on the source modules above and prior proven
AP model/private-pair infrastructure; it is not a conditional axiom. -/
theorem centered_exact_bound {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hcI : c∈Icc 1 n)
    (hc : ∀ S∈F,c∈S) :
    F.card ≤ n+(n-1).choose 2+APModels.centerDefect n c := by
  classical
  let A := F.filter (fun S=>4≤S.card ∧ ¬IsCrooked S)
  let C := F.filter (fun S=>4≤S.card ∧ IsCrooked S)
  have hAF : A⊆F := Finset.filter_subset _ _
  have hCF : C⊆F := Finset.filter_subset _ _
  have hsub : ∀ S∈A,S⊆Icc 1 n := fun S hS=>Finset.mem_powerset.mp (hF.1 (hAF hS))
  have hAP : ∀ S∈A,∃ k : ℕ∞,(S:Set ℕ).IsAPOfLength k := by
    intro S hS
    exact of_not_not (Finset.mem_filter.mp hS).2.2
  have hlarge : ∀ S∈A,4≤S.card := fun S hS=>(Finset.mem_filter.mp hS).2.1
  let M := makeAPModels hsub hAP hlarge (fun S hS=>hc S (hAF hS))
  let P := M.totalPairs
  have hforbid : ∀ Q∈P,insert c Q ∉ F := by
    intro Q hQ hT
    obtain ⟨d,S,hS,q,hQeq,hq⟩ := M.totalPair_spec hQ
    have hTsub : insert c Q ⊆ S := by
      apply Finset.insert_subset (hc S (hAF hS))
      rw [hQeq]
      exact Finset.insert_subset hq.1 (Finset.singleton_subset_iff.mpr hq.2.1)
    have hTcard : (insert c Q).card≤3 := by
      rw [hQeq]
      exact (Finset.card_insert_le _ _).trans (by
        have hqcard := Finset.card_insert_le q.1 ({q.2} : Finset ℕ)
        simp only [Finset.card_singleton] at hqcard; omega)
    have hne : insert c Q≠S := by
      intro heq
      rw [heq] at hTcard
      have h4 := hlarge S hS
      omega
    obtain ⟨k,hk,hAP'⟩ := hF.2 hT (hAF hS) hne
    rw [Finset.inter_eq_left.mpr hTsub,hQeq] at hAP'
    exact hq.2.2.2.2.2.2 ⟨k,hAP'⟩
  have hCG : C⊆F.filter (fun S=>4≤S.card) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨hCF hS,(Finset.mem_filter.mp hS).2.1⟩
  have hw : ∀ S∈C,∃ Q,IsWitnessPair S c Q ∧ Q∉P := by
    intro S hS
    have hcrooked := (Finset.mem_filter.mp hS).2.2
    obtain ⟨Q,hQ⟩ := exists_witness_pair hcrooked (hc S (hCF hS))
    refine ⟨Q,hQ,?_⟩
    intro hQP
    obtain ⟨d,T,hT,q,heq,hq⟩ := M.totalPair_spec hQP
    have hQT : Q⊆T := by
      rw [heq]
      exact Finset.insert_subset hq.1 (Finset.singleton_subset_iff.mpr hq.2.1)
    have hEq := witness_pair_private hF (hCF hS) (hAF hT) (hc S (hCF hS))
      (hc T (hAF hT)) hQ hQT
    exact hcrooked (hEq ▸ hAP T hT)
  have hbudget := centered_forbidden_budget hF hcI hc hCG (M.totalPairs_sub hsub) hforbid hw
  have hrest : (F.filter (fun S=>4≤S.card))\C=A := by
    ext S
    simp only [A,C,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  rw [hrest] at hbudget
  have hAPbudget := M.total_defect_bound hsub
  omega

end Erdos272Eventual
