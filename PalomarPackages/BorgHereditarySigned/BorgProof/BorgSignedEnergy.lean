module

public import BorgProof.BorgSignedModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! Exact lower and upper conditional-square budget for the actual intersecting
signed family. This supplies both the size inequality and equality incidence. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BorgSigned
namespace Energy

open Finset Product ANOVA Model BorgCross.Frob
open scoped BigOperators

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
variable [AddGroup κ]

lemma fibre_constant_on_shift
    (hq : (2:ℚ)≤q κ) {I : Family α κ} (hI : Intersecting I)
    {A : Finset α} {p : Row α κ} (hp : p∈I) (hB : p∈baseGraphs A)
    (t : κ) (x : Word α κ) (hx : x∈cylinder (translate p t)) :
    fibreMean A (centered (lift I)) x =
      if t=0 then 1-density (lift I) else -density (lift I) := by
  let c : ℚ := if t=0 then 1-density (lift I) else -density (lift I)
  change (∑ y : Word α κ, condition A x y * centered (lift I) y)=c
  have hC (y : Word α κ) :
      condition A x y * centered (lift I) y = condition A x y*c := by
    by_cases hy : ∀ i∈A, x i=y i
    · have hs := translate_base hB t
      have hx' := hx
      rw [cylinder_base_eq hs] at hx'
      have hxx := (Finset.mem_filter.mp hx').2
      have hyy : y∈cylinder (translate p t) := by
        rw [cylinder_base_eq hs]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((graph_eq_iff _ _ _).mpr hy).symm.trans hxx⟩
      have hm := shift_membership hI hp t y hyy
      congr 1
      by_cases ht : t=0
      · simp [centered,ind,c,ht,hm.mpr ht]
      · have hno : y∉lift I := fun h => ht (hm.mp h)
        simp [centered,ind,c,ht,hno]
    · simp [condition_value,hy]
  simp_rw [hC,←Finset.sum_mul]
  rw [condition_rowsum hq]
  ring

lemma fibre_energy_scaled (hq : (2:ℚ)≤q κ) (A : Finset α)
    (f : Word α κ → ℚ) :
    (q κ)^A.card * E f = ∑ x : Word α κ, cellMass (κ:=κ) A*(f x)^2 := by
  unfold E ANOVA.sq dot
  rw [Finset.sum_div,Finset.mul_sum,cellMass_eq hq]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma lower_one (hq : (2:ℚ)≤q κ) {F : Base α} {I : Family α κ}
    (hsub : I⊆signed F) (hI : Intersecting I) (A : Finset α) :
    ((bySupport I A).card:ℚ) *
      ((1-density (lift I))^2+(q κ-1)*density (lift I)^2) ≤
      (q κ)^A.card * E (fibreMean A (centered (lift I))) := by
  classical
  let pSet := bySupport I A
  let G := pSet ×ˢ (Finset.univ : Finset κ)
  let Cells : Row α κ × κ → Finset (Word α κ) :=
    fun pt => cylinder (translate pt.1 pt.2)
  let f := fibreMean A (centered (lift I))
  let d := density (lift I)
  let w := cellMass (κ:=κ) A
  let g : Word α κ → ℚ := fun x => w*(f x)^2
  have hb (p : Row α κ) (hp : p∈I) : p∈baseGraphs (support p) :=
    (mem_signed.mp (hsub hp)).2.2
  have hdis : (G : Set (Row α κ × κ)).PairwiseDisjoint Cells :=
    shift_cells_disjoint hI A hb
  have hle : ∑ x∈G.biUnion Cells, g x ≤ ∑ x : Word α κ, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
      mul_nonneg (cellMass_pos hq A).le (_root_.sq_nonneg (f x)))
  rw [Finset.sum_biUnion hdis] at hle
  have hcell (pt : Row α κ × κ) (hpt : pt∈G) :
      ∑ x∈Cells pt, g x =
        if pt.2=0 then (1-d)^2 else d^2 := by
    have hp := (Finset.mem_product.mp hpt).1
    have hpI := (Finset.mem_filter.mp hp).1
    have hpA := (Finset.mem_filter.mp hp).2
    have hpB := hb pt.1 hpI
    rw [hpA] at hpB
    have hmass := cylinder_mass hq (translate_base hpB pt.2)
    have hg : ∀ x∈Cells pt, g x =
        w * (if pt.2=0 then (1-d)^2 else d^2) := by
      intro x hx
      change w*(f x)^2=_
      have hf := fibre_constant_on_shift hq hI hpI hpB pt.2 x hx
      change f x = (if pt.2=0 then 1-d else -d) at hf
      rw [hf]
      by_cases ht : pt.2=0 <;> simp [ht]
    rw [Finset.sum_congr rfl hg,Finset.sum_const,nsmul_eq_mul]
    change (↑(Cells pt).card:ℚ)*(w*(if pt.2=0 then (1-d)^2 else d^2))=_
    rw [←mul_assoc]
    change ((cylinder (translate pt.1 pt.2)).card:ℚ)*cellMass (κ:=κ) A=1 at hmass
    rw [hmass,one_mul]
  rw [Finset.sum_congr rfl hcell] at hle
  have hs : (∑ t : κ, if t=0 then (1-d)^2 else d^2) =
      (1-d)^2+(q κ-1)*d^2 := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (0:κ))]
    have hh : ∀ t∈(Finset.univ.erase (0:κ)), (if t=0 then (1-d)^2 else d^2)=d^2 := by
      intro t ht
      simp [(Finset.mem_erase.mp ht).1]
    rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul]
    simp only [ite_true,Finset.card_erase_of_mem (Finset.mem_univ (0:κ)),Finset.card_univ]
    have hq' : 1≤Fintype.card κ := by unfold q at hq; exact_mod_cast (show (1:ℚ)≤Fintype.card κ by linarith)
    rw [Nat.cast_sub hq']
    unfold q
    ring
  change (∑ pt∈pSet ×ˢ (Finset.univ:Finset κ), if pt.2=0 then (1-d)^2 else d^2) ≤ _ at hle
  rw [Finset.sum_product] at hle
  simp only [hs,Finset.sum_const,nsmul_eq_mul] at hle
  have hfinal := fibre_energy_scaled hq A f
  change (q κ)^A.card * E f = ∑ x : Word α κ, g x at hfinal
  rw [←hfinal] at hle
  exact hle

def budget (F : Base α) (I : Family α κ) : ℚ :=
  ∑ A∈F, (q κ)^A.card * E (fibreMean A (centered (lift I)))

lemma lower (hq : (2:ℚ)≤q κ) {F : Base α} {I : Family α κ}
    (hsub : I⊆signed F) (hI : Intersecting I) :
    (I.card:ℚ)*((1-density (lift I))^2+(q κ-1)*density (lift I)^2) ≤
      budget F I := by
  rw [←support_partition hsub,Finset.sum_mul]
  exact Finset.sum_le_sum fun A _ => lower_one hq hsub hI A

lemma budget_components (hq : (2:ℚ)≤q κ) (F : Base α) (I : Family α κ) :
    budget F I = ∑ T : Finset α, weight (κ:=κ) F T * E (component T (centered (lift I))) := by
  unfold budget
  simp_rw [fibre_energy hq,Finset.mul_sum]
  have he (A : Finset α) :
      (∑ T∈A.powerset, (q κ)^A.card * E (component T (centered (lift I)))) =
      ∑ T : Finset α, (if T⊆A then (q κ)^A.card else 0) *
        E (component T (centered (lift I))) := by
    have ht : (Finset.univ.filter fun T : Finset α => T⊆A)=A.powerset := by
      ext T
      simp
    rw [←ht,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hT : T⊆A <;> simp [hT]
  simp_rw [he]
  rw [Finset.sum_comm]
  unfold weight
  simp_rw [Finset.sum_mul]

lemma weight_subset (hq : (2:ℚ)≤q κ) (F : Base α) {T S : Finset α} (hTS : T⊆S) :
    weight (κ:=κ) F S ≤ weight (κ:=κ) F T := by
  unfold weight
  apply Finset.sum_le_sum
  intro A _
  by_cases hs : S⊆A
  · simp [hs,Subset.trans hTS hs]
  · by_cases ht : T⊆A
    · simp [hs,ht,(pow_nonneg (q_pos hq).le A.card)]
    · simp [hs,ht]

lemma weight_upper (hq : (2:ℚ)≤q κ) (F : Base α) (T : Finset α) (hT : T.Nonempty) :
    weight (κ:=κ) F T ≤ q κ*largestStar (κ:=κ) F := by
  obtain ⟨i,hi⟩ := hT
  calc
    weight (κ:=κ) F T ≤ weight (κ:=κ) F {i} :=
      weight_subset hq F (Finset.singleton_subset_iff.mpr hi)
    _ = q κ*((star F i (0:κ)).card:ℚ) := (star_scaled hq F i (0:κ)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast star_le_largest hq F i (0:κ)) (q_pos hq).le

lemma upper (hq : (2:ℚ)≤q κ) (F : Base α) (I : Family α κ) :
    budget F I ≤ q κ*(largestStar (κ:=κ) F:ℚ)*
      (density (lift I)*(1-density (lift I))) := by
  rw [budget_components hq,←E_centered hq,parseval hq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  by_cases hT : T=∅
  · subst T
    rw [centered_empty hq,E_constant hq]
    norm_num
  · exact mul_le_mul_of_nonneg_right
      (weight_upper hq F T (Finset.nonempty_iff_ne_empty.mpr hT)) (E_nonneg hq _)

lemma weight_equality (hq : (2:ℚ)≤q κ) (F : Base α) (I : Family α κ)
    (heq : budget F I = q κ*(largestStar (κ:=κ) F:ℚ)*
      (density (lift I)*(1-density (lift I))))
    (T : Finset α) (_hT : T.Nonempty) (hE : E (component T (centered (lift I)))>0) :
    weight (κ:=κ) F T = q κ*(largestStar (κ:=κ) F:ℚ) := by
  let v := fun S : Finset α => E (component S (centered (lift I)))
  let C := q κ*(largestStar (κ:=κ) F:ℚ)
  have hzero : (∑ S : Finset α, (C-weight (κ:=κ) F S)*v S)=0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    change C*(∑ S : Finset α, E (component S (centered (lift I))))-
      (∑ S : Finset α, weight (κ:=κ) F S*E (component S (centered (lift I))))=0
    rw [←parseval hq,E_centered hq,←budget_components hq,heq]
    dsimp [C]
    ring
  have hn (S : Finset α) (_ : S∈(Finset.univ:Finset (Finset α))) :
      0≤(C-weight (κ:=κ) F S)*v S := by
    by_cases hS : S=∅
    · subst S
      change 0≤(C-weight (κ:=κ) F ∅)*E (component ∅ (centered (lift I)))
      rw [centered_empty hq,E_constant hq]
      ring_nf
      norm_num
    · have hu := weight_upper hq F S (Finset.nonempty_iff_ne_empty.mpr hS)
      exact mul_nonneg (sub_nonneg.mpr hu) (E_nonneg hq _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hzero T (Finset.mem_univ T)
  rcases mul_eq_zero.mp hz with hh|hh
  · exact (sub_eq_zero.mp hh).symm
  · exact (ne_of_gt hE hh).elim

lemma incidence_equality (hq : (2:ℚ)≤q κ) (F : Base α)
    (T : Finset α) (hW : weight (κ:=κ) F T=q κ*largestStar (κ:=κ) F)
    (i : α) (hi : i∈T) :
    (star F i (0:κ)).card=largestStar (κ:=κ) F ∧
      ∀ A∈F, i∈A → T⊆A := by
  have h1 := weight_subset hq F (Finset.singleton_subset_iff.mpr hi)
  have h2 := weight_upper hq F {i} (Finset.singleton_nonempty i)
  rw [hW] at h1
  have hW' : weight (κ:=κ) F {i}=q κ*largestStar (κ:=κ) F := le_antisymm h2 h1
  have hm := star_scaled hq F i (0:κ)
  rw [hW'] at hm
  have hcard : ((star F i (0:κ)).card:ℚ)=largestStar (κ:=κ) F :=
    mul_left_cancel₀ (q_nonzero hq) hm
  refine ⟨by exact_mod_cast hcard,?_⟩
  have hz : ∑ A∈F, ((if i∈A then (q κ)^A.card else 0)-
      (if T⊆A then (q κ)^A.card else 0))=0 := by
    rw [Finset.sum_sub_distrib]
    change (∑ A∈F, if i∈A then (q κ)^A.card else 0)-weight (κ:=κ) F T=0
    have hE : (∑ A∈F, if i∈A then (q κ)^A.card else 0)=weight (κ:=κ) F {i} := by
      unfold weight
      apply Finset.sum_congr rfl
      intro A _
      simp
    rw [hE,hW',hW,sub_self]
  have hn (A : Finset α) (_ : A∈F) :
      0≤(if i∈A then (q κ)^A.card else 0)-
        (if T⊆A then (q κ)^A.card else 0) := by
    by_cases ht : T⊆A
    · simp [ht,ht hi]
    · by_cases ha : i∈A <;> simp [ha,ht,pow_nonneg (q_pos hq).le]
  intro A hA ha
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz A hA
  by_contra ht
  have hh' : (q κ)^A.card=0 := by simpa only [ha,ht,ite_true,ite_false,sub_zero] using hh
  exact (ne_of_gt (pow_pos (q_pos hq) A.card)) hh' 

/-- Actual finite signed-EKR upper bound, with no hereditary hypothesis. -/
theorem signed_card_le (hq : (2:ℚ)≤q κ) {F : Base α} {I : Family α κ}
    (hsub : I⊆signed F) (hI : Intersecting I) :
    I.card≤largestStar (κ:=κ) F := by
  by_cases hN : I.Nonempty
  · let d := density (lift I)
    have hd := hamming_density hq (lift_intersecting hI) (lift_nonempty hsub hN)
    change 0<d ∧ d≤(q κ)⁻¹ at hd
    have hqd : q κ*d≤1 := by
      have := mul_le_mul_of_nonneg_left hd.2 (q_pos hq).le
      rw [mul_inv_cancel₀ (q_nonzero hq)] at this
      exact this
    have hhalf : 2*d≤1 := by
      have := mul_le_mul_of_nonneg_right hq hd.1.le
      linarith
    have hb : q κ*d*(1-d)>0 :=
      mul_pos (mul_pos (q_pos hq) hd.1) (by linarith)
    have hl := lower hq hsub hI
    have hu := upper hq F I
    change (I.card:ℚ)*((1-d)^2+(q κ-1)*d^2)≤budget F I at hl
    change budget F I≤q κ*(largestStar (κ:=κ) F:ℚ)*(d*(1-d)) at hu
    have hg : q κ*d*(1-d)≤(1-d)^2+(q κ-1)*d^2 := by
      have hh := mul_nonneg (show 0≤1-q κ*d by linarith) (show 0≤1-2*d by linarith)
      nlinarith
    have ht := (mul_le_mul_of_nonneg_left hg (show 0≤(I.card:ℚ) by positivity)).trans
      (hl.trans hu)
    have hc : (I.card:ℚ) ≤ largestStar (κ:=κ) F := by
      refine le_of_mul_le_mul_right ?_ hb
      convert ht using 1; ring
    exact_mod_cast hc
  · have he : I=∅ := Finset.not_nonempty_iff_eq_empty.mp hN
    simp [he]

lemma equality_ledgers (hq : (2:ℚ)≤q κ) {F : Base α} {I : Family α κ}
    (hsub : I⊆signed F) (hI : Intersecting I)
    (he : I.card=largestStar (κ:=κ) F) (hM : 0<largestStar (κ:=κ) F) :
    density (lift I)=(q κ)⁻¹ ∧
      budget F I=q κ*(largestStar (κ:=κ) F:ℚ)*
        (density (lift I)*(1-density (lift I))) := by
  let d := density (lift I)
  let m : ℚ := largestStar (κ:=κ) F
  have hm : 0<m := by dsimp [m]; exact_mod_cast hM
  have hN : I.Nonempty := Finset.card_pos.mp (he.symm ▸ hM)
  have hd := hamming_density hq (lift_intersecting hI) (lift_nonempty hsub hN)
  change 0<d ∧ d≤(q κ)⁻¹ at hd
  have hqd : q κ*d≤1 := by
    have hh := mul_le_mul_of_nonneg_left hd.2 (q_pos hq).le
    rw [mul_inv_cancel₀ (q_nonzero hq)] at hh
    exact hh
  have hhalf : 2*d≤1 := by
    have hh := mul_le_mul_of_nonneg_right hq hd.1.le
    linarith
  have hdiff : (1-d)^2+(q κ-1)*d^2-q κ*d*(1-d) =
      (1-q κ*d)*(1-2*d) := by ring
  have hnon := mul_nonneg (show 0≤1-q κ*d by linarith) (show 0≤1-2*d by linarith)
  have hl := lower hq hsub hI
  rw [he] at hl
  change m*((1-d)^2+(q κ-1)*d^2)≤budget F I at hl
  have hu := upper hq F I
  change budget F I≤q κ*m*(d*(1-d)) at hu
  have hgap : (1-d)^2+(q κ-1)*d^2≤q κ*d*(1-d) := by
    refine le_of_mul_le_mul_left ?_ hm
    convert hl.trans hu using 1; ring
  have hz : (1-q κ*d)*(1-2*d)=0 := by linarith
  have hqdEq : q κ*d=1 := by
    rcases mul_eq_zero.mp hz with h|h
    · linarith
    · have hh := mul_le_mul_of_nonneg_right hq hd.1.le
      linarith
  have hden : d=(q κ)⁻¹ := by
    apply (mul_left_cancel₀ (q_nonzero hq))
    rw [hqdEq,mul_inv_cancel₀ (q_nonzero hq)]
  refine ⟨hden,?_⟩
  apply le_antisymm hu
  have hh : (1-d)^2+(q κ-1)*d^2=q κ*d*(1-d) := by linarith
  rw [hh] at hl
  convert hl using 1; ring

end Energy
end BorgSigned
