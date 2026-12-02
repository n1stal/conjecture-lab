module
public import Adapted

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- A point in relative interior of the cone spanned by a set of rays. -/
def facePoint (F : Fan I k) (w : Finset I) : RVec k :=
  combo F.ray w (fun _=>1)

theorem facePoint_as_combo (F : Fan I k) (w σ : Finset I) (h:w⊆σ) :
    combo F.ray σ (fun r=>if r∈w then 1 else 0)=facePoint F w := by
  unfold facePoint
  ext j
  unfold combo
  have he : ∀ r∈σ,(if r∈w then (1:ℝ) else 0)*(F.ray r j:ℝ)=
    if r∈w then (1:ℝ)*(F.ray r j:ℝ) else 0 := by
    intro r _
    by_cases hm:r∈w<;>simp [hm]
  rw [sum_congr rfl he,← sum_filter]
  have hf : σ.filter (fun r=>r∈w)=w := by ext r; simp only [mem_filter]; exact ⟨And.right,fun hh=>⟨h hh,hh⟩⟩
  rw [hf]

theorem facePoint_coeff (F : Fan I k) {w σ:Finset I}
    (hσ:σ∈F.maxCones) (hw:w⊆σ) {r:I} (hr:r∈σ) :
    dotR (F.dual σ r) (facePoint F w)=if r∈w then 1 else 0 := by
  rw [← facePoint_as_combo F w σ hw,F.coeff_combo hσ hr]

theorem facePoint_outside (F : Fan I k) {w σ τ:Finset I}
    (hσ:σ∈F.maxCones) (hτ:τ∈F.maxCones) (hw:w⊆σ) (hbad:¬w⊆τ) :
    ∃ r∈τ,dotR (F.dual τ r) (facePoint F w)<0 := by
  by_contra! hn
  have hEq : combo F.ray σ (fun r=>if r∈w then 1 else 0)=
      combo F.ray τ (fun r=>dotR (F.dual τ r) (facePoint F w)) := by
    rw [facePoint_as_combo F w σ hw,F.reconstruct τ hτ]
  have hnn : ∀ r∈σ,0≤(if r∈w then (1:ℝ) else 0) := by intro r _;split<;>norm_num
  apply hbad
  intro r hr
  exact F.intersection σ hσ τ hτ _ _ hnn hn hEq r (hw hr) (by simp [hr])

/-- Arbitrary face-star completeness by finite perturbation. -/
theorem star_perturbation (F : Fan I k) {w σ0:Finset I}
    (hσ0:σ0∈F.maxCones) (hw:w⊆σ0) (x:RVec k) :
    ∃ t:ℝ,0<t ∧ ∃ σ∈F.maxCones,w⊆σ ∧ ∃ c:I→ℝ,
      (∀ r∈σ,0≤c r) ∧ combo F.ray σ c=(fun j=>facePoint F w j+t*x j) := by
  classical
  let bad := F.maxCones.filter (fun σ=>¬w⊆σ)
  have hlocal : ∀ σ∈bad,∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t→t<δ→
      ∃ r∈σ,dotR (F.dual σ r) (fun j=>facePoint F w j+t*x j)<0 := by
    intro σ hσ
    have hh := mem_filter.mp hσ
    obtain ⟨r,hr,hneg⟩ := facePoint_outside F hσ0 hh.1 hw hh.2
    obtain ⟨δ,hδ,hp⟩ := small_neg _ (dotR (F.dual σ r) x) hneg
    refine ⟨δ,hδ,fun t ht0 ht=>⟨r,hr,?_⟩⟩
    rw [dot_add_smul]
    exact hp t ht0 ht
  obtain ⟨δ,hδ,hbad⟩ := finite_small bad _ hlocal
  let t : ℝ := δ/2
  have ht0 : 0<t := by dsimp [t];linarith
  have htδ : t<δ := by dsimp [t];linarith
  obtain ⟨σ,hσ,c,hcn,hce⟩ := F.complete (fun j=>facePoint F w j+t*x j)
  have hwσ : w⊆σ := by
    by_contra hnot
    have hb : σ∈bad := mem_filter.mpr ⟨hσ,hnot⟩
    obtain ⟨r,hr,hn⟩ := hbad t ht0 htδ σ hb
    rw [← hce,F.coeff_combo hσ hr] at hn
    exact not_lt_of_ge (hcn r hr) hn
  exact ⟨t,ht0,σ,hσ,hwσ,c,hcn,hce⟩

/-- A codimension-one wall has exactly one extra ray in every
maximal cone containing it. -/
theorem wall_one_extra (F : Fan I k) {w σ:Finset I}
    (hσ:σ∈F.maxCones) (hw:w⊆σ) (hc:w.card=k+1) :
    ∃ a,a∉w ∧ σ=insert a w := by
  have he : (σ\w).card=1 := by rw [card_sdiff_of_subset hw,F.card σ hσ,hc];omega
  obtain ⟨a,ha⟩ := card_eq_one.mp he
  have hmem : a∈σ\w := by rw [ha];simp
  refine ⟨a,(mem_sdiff.mp hmem).2,?_⟩
  have hh : σ = w∪(σ\w) := by
    ext x; simp only [mem_union,mem_sdiff]
    constructor
    · intro hx;by_cases hz:x∈w
      · exact Or.inl hz
      · exact Or.inr ⟨hx,hz⟩
    · rintro (hx|hx)
      · exact hw hx
      · exact hx.1
  rw [hh,ha]
  ext x;simp

/-- For every maximal cone on a wall, completeness supplies a second
maximal cone on the opposite side. -/
theorem other_wall_cone (F : Fan I k) (w:Finset I) (hc:w.card=k+1)
    (a:I) (ha:a∉w) (hσ:insert a w∈F.maxCones) :
    ∃ c:I,c∉w ∧ c≠a ∧ insert c w∈F.maxCones := by
  let x : RVec k := fun j=> -(F.ray a j:ℝ)
  obtain ⟨t,ht,τ,hτ,hw,c,hcn,hce⟩ := star_perturbation F hσ (subset_insert _ _) x
  obtain ⟨b,hb,he⟩ := wall_one_extra F hτ hw hc
  refine ⟨b,hb,?_,he ▸ hτ⟩
  intro hab
  subst b
  subst τ
  have hneg : dotR (F.dual (insert a w) a) (fun j=>facePoint F w j+t*x j)<0 := by
    rw [dot_add_smul,facePoint_coeff F hσ (subset_insert _ _) (mem_insert_self _ _)]
    have hd : dotR (F.dual (insert a w) a) x = -1 := by
      have hh := dot_cast (F.dual (insert a w) a) (F.ray a)
      rw [F.dual_pair (insert a w) hσ a (mem_insert_self _ _) a (mem_insert_self _ _)] at hh
      norm_num at hh
      unfold x dotR
      simp only [mul_neg,sum_neg_distrib]
      exact congrArg Neg.neg hh
    rw [hd]
    simp [ha,ht]
  rw [← hce,F.coeff_combo hσ (mem_insert_self _ _)] at hneg
  exact not_lt_of_ge (hcn a (mem_insert_self _ _)) hneg

#print axioms other_wall_cone
end DouaiStar


