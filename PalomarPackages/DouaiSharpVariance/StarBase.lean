module
public import FanCore

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

theorem finite_small {A : Type*} [DecidableEq A] (s : Finset A) (P : A→ℝ→Prop)
    (h : ∀ a∈s,∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t→t<δ→P a t) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t→t<δ→∀ a∈s,P a t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a s ha ih =>
    obtain ⟨d,hd,hdp⟩ := h a (mem_insert_self _ _)
    obtain ⟨e,he,hep⟩ := ih (fun b hb=>h b (mem_insert_of_mem hb))
    refine ⟨min d e,lt_min hd he,?_⟩
    intro t ht0 ht a' ha'
    rcases mem_insert.mp ha' with hEq|hMem
    · subst a'; exact hdp t ht0 (lt_of_lt_of_le ht (min_le_left _ _))
    · exact hep t ht0 (lt_of_lt_of_le ht (min_le_right _ _)) _ hMem

theorem small_neg (a b : ℝ) (ha : a<0) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t→t<δ→a+t*b<0 := by
  by_cases hb : b≤0
  · exact ⟨1,by norm_num,fun t ht0 _=> by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0.le hb]⟩
  · have hbp : 0<b := lt_of_not_ge hb
    refine ⟨(-a)/b,div_pos (by linarith) hbp,?_⟩
    intro t ht0 ht
    have hh := (lt_div_iff₀ hbp).mp ht
    linarith

theorem small_pos (a b : ℝ) (ha : 0<a) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t→t<δ→0<a+t*b := by
  obtain ⟨δ,hδ,hp⟩ := small_neg (-a) (-b) (by linarith)
  exact ⟨δ,hδ,fun t ht0 ht=>by have hh := hp t ht0 ht;linarith⟩

def Face.starCones {F : Fan I k} (R : Face I k F) : Finset (Finset I) :=
  F.maxCones.filter (fun σ=>R.rho⊆σ)

def Face.starRays {F : Fan I k} (R : Face I k F) : Finset I :=
  (R.starCones.biUnion id)\R.rho

theorem Face.starCone_mem {F : Fan I k} (R : Face I k F) {σ : Finset I} :
    σ∈R.starCones ↔ σ∈F.maxCones ∧ R.rho⊆σ := by simp [Face.starCones]

theorem Face.starRay_mem {F : Fan I k} (R : Face I k F) {a : I} :
    a∈R.starRays ↔ a∉R.rho ∧ ∃ σ∈R.starCones,a∈σ := by
  simp [Face.starRays,and_comm]

theorem Face.extras_mem {F : Fan I k} (R : Face I k F) {σ : Finset I}
    (hσ : σ∈R.starCones) {a : I} (ha : a∈σ) (hna : a∉R.rho) : a∈R.starRays :=
  R.starRay_mem.mpr ⟨hna,σ,hσ,ha⟩

theorem Face.starRay_primitive {F : Fan I k} (R : Face I k F) {a : I} (ha : a∈R.starRays) :
    Primitive (projZ (F.ray a)) := by
  obtain ⟨hna,σ,hσ,haσ⟩ := R.starRay_mem.mp ha
  have hstar := R.starCone_mem.mp hσ
  obtain ⟨b,c,hbc,hnb,hnc,hσeq⟩ := R.extra_pair hstar.1 hstar.2
  have hcase : a=b∨a=c := by
    rw [hσeq] at haσ
    simpa [hna] using haσ
  have hbσ : b∈σ := by rw [hσeq];simp
  have hcσ : c∈σ := by rw [hσeq];simp
  have hd := R.proj_det_unit hstar.1 hstar.2 hbc hbσ hcσ hnb hnc
  rcases hd with hd|hd
  · rcases hcase with rfl|rfl
    · exact primitive_left hd
    · exact primitive_right hd
  · have hd' : det (projZ (F.ray c)) (projZ (F.ray b))=1 := by rw [det_antisymm,hd];decide
    rcases hcase with rfl|rfl
    · exact primitive_right hd'
    · exact primitive_left hd'

def Face.point {F : Fan I k} (R : Face I k F) : RVec k :=
  combo F.ray R.rho (fun _=>1)

theorem Face.point_as_combo {F : Fan I k} (R : Face I k F) {σ:Finset I}
    (hσ : R.rho⊆σ) :
    combo F.ray σ (fun r=>if r∈R.rho then 1 else 0)=R.point := by
  unfold Face.point
  ext j
  unfold combo
  have he : ∀ r∈σ,(if r∈R.rho then (1:ℝ) else 0)*(F.ray r j:ℝ)=
    if r∈R.rho then (1:ℝ)*(F.ray r j:ℝ) else 0 := by
    intro r _
    by_cases hm:r∈R.rho<;>simp [hm]
  rw [sum_congr rfl he,← sum_filter]
  have hf : σ.filter (fun r=>r∈R.rho)=R.rho := by ext r; simp only [mem_filter]; exact ⟨And.right,fun h=>⟨hσ h,h⟩⟩
  rw [hf]

theorem Face.point_coeff {F : Fan I k} (R : Face I k F) {σ:Finset I}
    (hσ : σ∈F.maxCones) (hrho : R.rho⊆σ) {r:I} (hr : r∈σ) :
    dotR (F.dual σ r) R.point=if r∈R.rho then 1 else 0 := by
  rw [← R.point_as_combo hrho,F.coeff_combo hσ hr]

theorem Face.point_proj_zero {F : Fan I k} (R : Face I k F) : projR R.point=(0,0) := by
  apply Prod.ext <;> unfold projR Face.point combo
  · change (∑ r∈R.rho,(1:ℝ)*(F.ray r (.inr false):ℝ))=0
    apply sum_eq_zero
    intro r hr
    have h := congrArg Prod.fst (R.proj_base_zero hr)
    change F.ray r (.inr false)=0 at h
    simp [h]
  · change (∑ r∈R.rho,(1:ℝ)*(F.ray r (.inr true):ℝ))=0
    apply sum_eq_zero
    intro r hr
    have h := congrArg Prod.snd (R.proj_base_zero hr)
    change F.ray r (.inr true)=0 at h
    simp [h]

/-- The relative-interior point of the chosen face belongs only to
maximal cones containing that face. A non-containing maximal cone
has a strictly negative dual coordinate there. -/
theorem Face.negative_outside {F : Fan I k} (R : Face I k F) {σ:Finset I}
    (hσ : σ∈F.maxCones) (hbad : ¬R.rho⊆σ) :
    ∃ r∈σ,dotR (F.dual σ r) R.point<0 := by
  by_contra! hn
  obtain ⟨τ,hτ,hρτ⟩ := R.containing
  have hEq : combo F.ray τ (fun r=>if r∈R.rho then 1 else 0)=
      combo F.ray σ (fun r=>dotR (F.dual σ r) R.point) := by
    rw [R.point_as_combo hρτ,F.reconstruct σ hσ]
  have hnn : ∀ r∈τ,0≤(if r∈R.rho then (1:ℝ) else 0) := by intro r _;split<;>norm_num
  apply hbad
  intro r hr
  exact F.intersection τ hτ σ hσ _ _ hnn hn hEq r (hρτ hr) (by simp [hr])

/-- For any real direction, move a sufficiently small distance from a
relative-interior point of ρ. Completeness picks a cone in the star.
This finite perturbation avoids assuming quotient-star completeness. -/
theorem Face.star_covers_perturbation {F : Fan I k} (R : Face I k F) (x : RVec k) :
    ∃ t:ℝ,0<t ∧ ∃ σ∈R.starCones, ∃ c : I→ℝ, (∀ a∈σ,0≤c a) ∧
      combo F.ray σ c=(fun j=>R.point j+t*x j) := by
  classical
  let bad := F.maxCones.filter (fun σ=>¬R.rho⊆σ)
  have hlocal : ∀ σ∈bad,∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t→t<δ→
      ∃ r∈σ,dotR (F.dual σ r) (fun j=>R.point j+t*x j)<0 := by
    intro σ hσ
    have hh := mem_filter.mp hσ
    obtain ⟨r,hr,hneg⟩ := R.negative_outside hh.1 hh.2
    obtain ⟨δ,hδ,hp⟩ := small_neg _ (dotR (F.dual σ r) x) hneg
    refine ⟨δ,hδ,fun t ht0 ht=>⟨r,hr,?_⟩⟩
    rw [dot_add_smul]
    exact hp t ht0 ht
  obtain ⟨δ,hδ,hbad⟩ := finite_small bad _ hlocal
  let t : ℝ := δ/2
  have ht0 : 0<t := by dsimp [t];linarith
  have htδ : t<δ := by dsimp [t];linarith
  obtain ⟨σ,hσ,c,hcn,hce⟩ := F.complete (fun j=>R.point j+t*x j)
  have hrho : R.rho⊆σ := by
    by_contra hnot
    have hb : σ∈bad := mem_filter.mpr ⟨hσ,hnot⟩
    obtain ⟨r,hr,hn⟩ := hbad t ht0 htδ σ hb
    rw [← hce,F.coeff_combo hσ hr] at hn
    exact not_lt_of_ge (hcn r hr) hn
  exact ⟨t,ht0,σ,R.starCone_mem.mpr ⟨hσ,hrho⟩,c,hcn,hce⟩

#print axioms Face.star_covers_perturbation
end DouaiStar


