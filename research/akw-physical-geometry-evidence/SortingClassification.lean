import RankDeficient

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix

def uniform (I : Type*) [Fintype I] : I → ℝ := fun _ => (Fintype.card I : ℝ)⁻¹

theorem mass_uniform (I : Type*) [Fintype I] [Nonempty I] : mass (uniform I)=1 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mass,uniform,h]

theorem eq_uniform_of_const {I : Type*} [Fintype I] [Nonempty I] {x : I → ℝ}
    (h : ∀ i j, x i=x j) (hm : mass x=1) : x=uniform I := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext i
  have hh : (Fintype.card I : ℝ) * x i = 1 := by
    have hs : mass x = ∑ _j : I, x i := Finset.sum_congr rfl (fun j _ => h j i)
    simpa [hm] using hs.symm
  change x i = (Fintype.card I : ℝ)⁻¹
  field_simp; linarith

theorem sum_slots (m k : ℕ) : (∑ s : Uslot m k, slotM s) = 1 := by
  simp [slotM,Fintype.sum_sum_type,Matrix.sum_single_one]

theorem pencil_const {m k : ℕ} {I : Type*} (c : ℝ) (σ : Uslot m k ≃ I) :
    pencil (fun _ : I => c) σ = c • 1 := by
  rw [pencil,← Finset.smul_sum,sum_slots]

theorem uniform_pencil_mem {m k : ℕ} (I : Type*) [Fintype I] [Nonempty I] :
    uniform I ∈ unorderedPencilSet (m:=m) (k:=k) I := by
  refine ⟨fun i => by simp [uniform], mass_uniform I, (permAPPT_iff_psd _).mpr ?_⟩
  intro σ; unfold uniform; rw [pencil_const]
  exact (PosSemidef.one).smul (by positivity)

theorem uniform_sorted_extreme {m k : ℕ} (I : Type*) [Fintype I] [LinearOrder I] [Nonempty I] :
    uniform I ∈ (sortedFullPencilSet m k I).extremePoints ℝ := by
  refine ⟨⟨uniform_pencil_mem I,fun _ _ _ => le_rfl⟩,?_⟩
  intro y hy z hz hs; rcases hs with ⟨a,b,ha,hb,_,hh⟩
  have h (i) : a*y i+b*z i = uniform I i := congrFun hh i
  have e (i j : I) (hij : i≤j) : y j=y i :=
    eq_of_lower_chord ha hb (hy.2 hij) (hz.2 hij) ((h j).trans (h i).symm)
  apply eq_uniform_of_const _ hy.1.2.1
  intro i j; rcases le_total i j with hl|hl
  · exact (e i j hl).symm
  · exact e j i hl

theorem uniform_not_unrestricted_extreme {m k : ℕ} (I : Type*) [Fintype I] [DecidableEq I]
    [Nontrivial I] : uniform I ∉ (unorderedPencilSet (m:=m) (k:=k) I).extremePoints ℝ := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let h : I → ℝ := Pi.single i 1 - Pi.single j 1
  have hm : mass h=0 := by simp [h,mass,Pi.sub_apply,Finset.sum_sub_distrib,Pi.single_apply]
  have hc : 0<(Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hk (σ : Uslot m k ≃ I) (v) (hv : pencil (uniform I) σ *ᵥ v=0) : pencil h σ *ᵥ v=0 := by
    unfold uniform at hv; rw [pencil_const,smul_mulVec,one_mulVec] at hv
    have hz : v=0 := (smul_eq_zero.mp hv).resolve_left (inv_ne_zero hc.ne')
    simp [hz]
  obtain ⟨d,hd,hδ⟩ := feasible_radius (uniform_pencil_mem I)
    (fun _ => inv_pos.mpr hc) hm hk
  exact no_extreme_from_bump hd (hδ d (by simp [abs_of_pos hd])) (hδ (-d) (by simp [abs_of_pos hd]))
    ⟨i,by simp [h,Pi.single_apply,hij]⟩

/-- AKW §5.1: uniform is exactly the additional extreme point caused by ordering.
The full finite Hildebrand-condition set has no ordering restriction. -/
theorem sorted_extreme_classification {m k : ℕ} (hm : 2≤m) (I : Type*) [Fintype I]
    [LinearOrder I] [Nontrivial I] (base : Uslot m k ≃ I) :
    (sortedFullPencilSet m k I).extremePoints ℝ =
      {uniform I} ∪ ((unorderedPencilSet (m:=m) (k:=k) I).extremePoints ℝ ∩ {x | Antitone x}) := by
  ext x
  constructor
  · intro hx
    by_cases hu : x=uniform I
    · exact Or.inl hu
    apply Or.inr; refine ⟨?_,hx.1.2⟩
    by_cases hp : ∀ i, 0<x i
    · apply fullrank_sorting hx hp
      by_contra h
      apply hu; apply eq_uniform_of_const _ hx.1.1.2.1
      intro i j
      by_contra hij; exact h ⟨i,j,hij⟩
    · push Not at hp
      obtain ⟨i,hi⟩ := hp
      exact rank_deficient_extreme hm base hx.1.1 (le_antisymm hi (hx.1.1.1 i))
  · intro h; rcases h with hu|⟨he,ho⟩
    · change x=uniform I at hu; rw [hu]; exact uniform_sorted_extreme I
    · exact ⟨⟨he.1,ho⟩,fun _ hy _ hz hs => he.2 hy.1 hz.1 hs⟩

#print axioms sorted_extreme_classification
#print axioms uniform_not_unrestricted_extreme
end
end AKW
