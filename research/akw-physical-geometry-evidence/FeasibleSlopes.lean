import BlockVanish

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix

theorem common_radius {J : Type*} [Fintype J] {P : J → ℝ → Prop}
    (h : ∀ j, ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| ≤ d → P j t) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| ≤ d → ∀ j, P j t := by
  classical
  have gen (s : Finset J) : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| ≤ d → ∀ j ∈ s, P j t := by
    induction s using Finset.induction with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert i s _ ih =>
      obtain ⟨d,hd,hh⟩ := ih
      obtain ⟨e,he,hi⟩ := h i
      refine ⟨min d e, lt_min hd he, ?_⟩
      intro t ht j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi t (ht.trans (min_le_right _ _))
      · exact hh t (ht.trans (min_le_left _ _)) _ hj
  obtain ⟨d,hd,hh⟩ := gen Finset.univ
  exact ⟨d,hd,fun t ht j => hh t ht j (Finset.mem_univ _)⟩

theorem small_nonneg {a : ℝ} (ha : 0<a) (b : ℝ) :
    ∃ d : ℝ, 0<d ∧ ∀ t : ℝ, |t| ≤ d → 0 ≤ a+t*b := by
  have hp : 0 < 1+|b| := by positivity
  refine ⟨a/(1+|b|),by positivity,?_⟩
  intro t ht
  have hu := (le_div_iff₀ hp).mp ht
  have hv : |t*b|≤a := by rw [abs_mul]; linarith [abs_nonneg t]
  linarith [(abs_le.mp hv).1]

variable {I : Type*} [Fintype I] {m k : ℕ}

def bump (x h : I → ℝ) (t : ℝ) := fun i => x i+t*h i

omit [Fintype I] in
theorem pencil_bump (x h : I → ℝ) (t : ℝ) (σ : Uslot m k ≃ I) :
    pencil (bump x h t) σ = pencil x σ + t • pencil h σ := by
  unfold bump; simpa only [one_mul,one_smul] using pencil_chord 1 t x h σ

theorem mass_bump (x h : I → ℝ) (t : ℝ) : mass (bump x h t) = mass x + t*mass h := by
  unfold bump; simpa only [one_mul] using mass_chord 1 t x h

theorem feasible_radius {x h : I → ℝ} (hx : x ∈ unorderedPencilSet (m:=m) (k:=k) I)
    (hpos : ∀ i, 0 < x i) (hm : mass h = 0)
    (hk : ∀ (σ : Uslot m k ≃ I) v, pencil x σ *ᵥ v=0 → pencil h σ *ᵥ v=0) :
    ∃ d : ℝ, 0<d ∧ ∀ t : ℝ, |t| ≤ d → bump x h t ∈ unorderedPencilSet (m:=m) (k:=k) I := by
  classical
  obtain ⟨d,hd,hδ⟩ := common_radius (fun i => small_nonneg (hpos i) (h i))
  obtain ⟨e,he,hε⟩ := common_radius (fun σ : Uslot m k ≃ I =>
    psd_of_small_kernel_slope ((permAPPT_iff_psd x).mp hx.2.2 σ) (pencil_hermitian h σ) (hk σ))
  refine ⟨min d e,lt_min hd he,?_⟩
  intro t ht
  refine ⟨hδ t (ht.trans (min_le_left _ _)), ?_, (permAPPT_iff_psd _).mpr ?_⟩
  · rw [mass_bump,hx.2.1,hm]; ring
  · intro σ; rw [pencil_bump]; exact hε t (ht.trans (min_le_right _ _)) σ

variable [LinearOrder I]

theorem sorted_radius {x h : I → ℝ} (ho : Antitone x)
    (hb : ∀ i j, x i = x j → h i=h j) :
    ∃ d : ℝ, 0<d ∧ ∀ t : ℝ, |t| ≤ d → Antitone (bump x h t) := by
  classical
  have per (p : I×I) : ∃ d : ℝ, 0<d ∧ ∀ t : ℝ, |t| ≤ d →
      (p.1 ≤ p.2 → bump x h t p.2 ≤ bump x h t p.1) := by
    rcases p with ⟨i,j⟩
    by_cases hij : i≤j
    · by_cases eq : x i=x j
      · exact ⟨1,zero_lt_one,fun t _ _ => by simp [bump,eq,hb i j eq]⟩
      · obtain ⟨d,hd,hh⟩ := small_nonneg (sub_pos.mpr (lt_of_le_of_ne (ho hij) (Ne.symm eq))) (h i-h j)
        exact ⟨d,hd,fun t ht _ => by have := hh t ht; dsimp [bump]; linarith [mul_sub t (h i) (h j)]⟩
    · exact ⟨1,zero_lt_one,fun _ _ hp => False.elim (hij hp)⟩
  obtain ⟨d,hd,hh⟩ := common_radius per
  exact ⟨d,hd,fun t ht i j hij => hh t ht (i,j) hij⟩

def sortedFullPencilSet (m k : ℕ) (I : Type*) [Fintype I] [LinearOrder I] : Set (I→ℝ) :=
  unorderedPencilSet (m:=m) (k:=k) I ∩ {x | Antitone x}

omit [Fintype I] [LinearOrder I] in
theorem no_extreme_from_bump {C : Set (I → ℝ)} {x h : I → ℝ} {d : ℝ} (hd : 0<d)
    (hp : bump x h d ∈ C) (hn : bump x h (-d) ∈ C) (hne : ∃ i, h i≠0) :
    x ∉ C.extremePoints ℝ := by
  intro he
  have eq : bump x h d = x := he.2 hp hn (by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    change (1/2)*(x i+d*h i)+(1/2)*(x i+(-d)*h i) = x i
    ring)
  obtain ⟨i,hnon⟩ := hne
  have eqi := congrFun eq i
  change x i + d*h i = x i at eqi
  exact hnon ((mul_eq_zero.mp (by linarith : d*h i=0)).resolve_left hd.ne')

theorem no_sorted_extreme_of_active_slope {x h : I → ℝ}
    (hx : x ∈ sortedFullPencilSet m k I) (hpos : ∀ i, 0<x i)
    (hm : mass h=0) (hb : ∀ i j, x i=x j → h i=h j) (hne : ∃ i, h i ≠ 0)
    (hk : ∀ (σ : Uslot m k ≃ I) v, pencil x σ *ᵥ v=0 → pencil h σ *ᵥ v=0) :
    x ∉ (sortedFullPencilSet m k I).extremePoints ℝ := by
  obtain ⟨e,he,hε⟩ := feasible_radius hx.1 hpos hm hk
  obtain ⟨f,hf,hφ⟩ := sorted_radius hx.2 hb
  let d := min e f
  have hd : 0<d := lt_min he hf
  have both (t : ℝ) (ht : |t|≤d) : bump x h t ∈ sortedFullPencilSet m k I :=
    ⟨hε t (ht.trans (min_le_left _ _)), hφ t (ht.trans (min_le_right _ _))⟩
  exact no_extreme_from_bump hd (both d (by simp [abs_of_pos hd]))
    (both (-d) (by simp [abs_of_pos hd])) hne

end
end AKW
