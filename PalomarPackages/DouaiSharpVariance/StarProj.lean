module
public import StarBase

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

def lift2 {k : Nat} (x : RRay) : RVec k :=
  Sum.elim (fun _=>0) (fun b=>if b then x.2 else x.1)

theorem proj_lift2 {k : Nat} (x : RRay) : projR (lift2 (k:=k) x)=x := by
  apply Prod.ext <;> simp [projR,lift2]

theorem proj_castV (z : ZVec k) : projR (castV z)=castRay (projZ z) := rfl

theorem proj_perturb (p x : RVec k) (t:ℝ) :
    projR (fun j=>p j+t*x j)=addR (projR p) (scaleR t (projR x)) := rfl

theorem Face.proj_combo_pair {F : Fan I k} (R : Face I k F)
    {σ : Finset I} {a b : I} (hna:a∉R.rho) (hnb:b∉R.rho) (hab:a≠b)
    (he:σ=R.rho∪{a,b}) (c:I→ℝ) :
    projR (combo F.ray σ c)=addR (scaleR (c a) (castRay (projZ (F.ray a))))
      (scaleR (c b) (castRay (projZ (F.ray b)))) := by
  have hdis : Disjoint R.rho ({a,b}:Finset I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hy with he|he
    · subst x; exact hna hx
    · simp only [mem_singleton] at he; subst x; exact hnb hx
  have hz (j:Bool) : (∑ r∈R.rho,c r*(F.ray r (.inr j):ℝ))=0 := by
    apply sum_eq_zero
    intro r hr
    have h := R.proj_base_zero hr
    cases j
    · have hh := congrArg Prod.fst h
      change F.ray r (.inr false)=0 at hh
      simp [hh]
    · have hh := congrArg Prod.snd h
      change F.ray r (.inr true)=0 at hh
      simp [hh]
  subst σ
  apply Prod.ext <;> simp only [projR,combo,addR,scaleR,castRay,projZ]
  · rw [sum_union hdis,hz false,sum_pair hab]
    ring
  · rw [sum_union hdis,hz true,sum_pair hab]
    ring

/-- Projection of the star covers the actual real quotient plane, as
proved by the finite perturbation argument and normalization by t. -/
theorem Face.projected_cover {F : Fan I k} (R : Face I k F) (x : RRay) :
    ∃ σ∈R.starCones,∃ a b : I,a≠b ∧ a∉R.rho ∧ b∉R.rho ∧
      σ=R.rho∪{a,b} ∧ ∃ α β : ℝ,0≤α ∧ 0≤β ∧
        x=addR (scaleR α (castRay (projZ (F.ray a))))
          (scaleR β (castRay (projZ (F.ray b)))) := by
  obtain ⟨t,ht,σ,hσ,c,hcn,hce⟩ := R.star_covers_perturbation (lift2 x)
  have hs := R.starCone_mem.mp hσ
  obtain ⟨a,b,hab,hna,hnb,he⟩ := R.extra_pair hs.1 hs.2
  have ha : a∈σ := by rw [he];simp
  have hb : b∈σ := by rw [he];simp
  have hproj := congrArg projR hce
  rw [R.proj_combo_pair hna hnb hab he,proj_perturb,R.point_proj_zero,proj_lift2] at hproj
  refine ⟨σ,hσ,a,b,hab,hna,hnb,he,c a/t,c b/t,
    div_nonneg (hcn a ha) ht.le,div_nonneg (hcn b hb) ht.le,?_⟩
  apply Prod.ext
  · have hh := congrArg Prod.fst hproj
    simp [addR,scaleR] at hh ⊢
    field_simp [ne_of_gt ht]
    linarith
  · have hh := congrArg Prod.snd hproj
    simp [addR,scaleR] at hh ⊢
    field_simp [ne_of_gt ht]
    linarith

theorem dotR_proj_of_annihilates (u : ZVec k) (v : RVec k)
    (h : ∀ i,u (.inl i)=0) :
    dotR u v=(u (.inr false):ℝ)*(projR v).1+(u (.inr true):ℝ)*(projR v).2 := by
  unfold dotR projR
  rw [Fintype.sum_sum_type]
  simp [h,add_comm]

/-- A quotient vector lying in a projected cone has nonnegative dual
coordinates at its two extra rays. This also applies to any extra
row, whether the original point was in that cone or not. -/
theorem Face.extra_dot_nonneg {F : Fan I k} (R : Face I k F)
    {σ : Finset I} (hσ : σ∈F.maxCones) (hrho : R.rho⊆σ)
    {a b r z : I} (ha:a∈σ) (hb:b∈σ) (hr:r∈σ) (hnr:r∉R.rho)
    (α β : ℝ) (hα : 0≤α) (hβ : 0≤β)
    (hq : castRay (projZ (F.ray z))=
      addR (scaleR α (castRay (projZ (F.ray a)))) (scaleR β (castRay (projZ (F.ray b))))) :
    0≤dotR (F.dual σ r) (castV (F.ray z)) := by
  have h0 := R.dual_extra_annihilates hσ hrho hr hnr
  have hlin : dotR (F.dual σ r) (castV (F.ray z))=
      α*dotR (F.dual σ r) (castV (F.ray a))+
      β*dotR (F.dual σ r) (castV (F.ray b)) := by
    rw [dotR_proj_of_annihilates _ _ h0,dotR_proj_of_annihilates _ _ h0,
      dotR_proj_of_annihilates _ _ h0]
    simp only [proj_castV]
    rw [hq]
    unfold addR scaleR
    ring
  have hda : dotR (F.dual σ r) (castV (F.ray a))=(if r=a then 1 else 0) := by
    rw [dot_cast,F.dual_pair σ hσ r hr a ha]
    split<;>norm_num
  have hdb : dotR (F.dual σ r) (castV (F.ray b))=(if r=b then 1 else 0) := by
    rw [dot_cast,F.dual_pair σ hσ r hr b hb]
    split<;>norm_num
  rw [hlin,hda,hdb]
  split<;>split<;>simp [hα,hβ,add_nonneg]

/-- Key intersection lemma: if a surviving star ray projects into the
closed projected cone σ, that original ray itself is a generator of σ.
Use p+εz with p interior to ρ to lift the intersection. -/
theorem Face.projected_ray_mem {F : Fan I k} (R : Face I k F)
    {σ : Finset I} (hσ : σ∈R.starCones) {a b z : I}
    (ha:a∈σ) (hb:b∈σ) (hz:z∈R.starRays)
    (α β : ℝ) (hα : 0≤α) (hβ : 0≤β)
    (hq : castRay (projZ (F.ray z))=
      addR (scaleR α (castRay (projZ (F.ray a)))) (scaleR β (castRay (projZ (F.ray b))))) :
    z∈σ := by
  classical
  have hs := R.starCone_mem.mp hσ
  obtain ⟨hnz,τ,hτ,hzτ⟩ := R.starRay_mem.mp hz
  have ht := R.starCone_mem.mp hτ
  have hlocal : ∀ r∈R.rho,∃ δ:ℝ,0<δ ∧ ∀ e:ℝ,0<e→e<δ→
      0<1+e*dotR (F.dual σ r) (castV (F.ray z)) := by
    intro r hr
    exact small_pos 1 _ (by norm_num)
  obtain ⟨δ,hδ,hsmall⟩ := finite_small R.rho _ hlocal
  let e : ℝ := δ/2
  have he0 : 0<e := by dsimp [e];linarith
  have heδ : e<δ := by dsimp [e];linarith
  let x : RVec k := fun j=>R.point j+e*castV (F.ray z) j
  let c : I→ℝ := fun r=>dotR (F.dual τ r) x
  let d : I→ℝ := fun r=>dotR (F.dual σ r) x
  have hcn : ∀ r∈τ,0≤c r := by
    intro r hr
    have hp : c r=(if r∈R.rho then 1 else 0)+e*(if r=z then 1 else 0) := by
      unfold c x
      rw [dot_add_smul,R.point_coeff ht.1 ht.2 hr,dot_cast,F.dual_pair τ ht.1 r hr z hzτ]
      split<;>split<;>simp
    rw [hp]
    split<;>split<;>simp<;>linarith
  have hcz : 0<c z := by
    unfold c x
    rw [dot_add_smul,R.point_coeff ht.1 ht.2 hzτ,dot_cast,F.dual_pair τ ht.1 z hzτ z hzτ]
    simp [hnz,he0]
  have hdn : ∀ r∈σ,0≤d r := by
    intro r hr
    unfold d x
    rw [dot_add_smul,R.point_coeff hs.1 hs.2 hr]
    by_cases hmem:r∈R.rho
    · rw [ite_eq_left hmem]
      exact (hsmall e he0 heδ r hmem).le
    · rw [ite_eq_right hmem,zero_add]
      exact mul_nonneg he0.le (R.extra_dot_nonneg hs.1 hs.2 ha hb hr hmem α β hα hβ hq)
  have heq : combo F.ray τ c=combo F.ray σ d := by
    unfold c d
    rw [F.reconstruct τ ht.1,F.reconstruct σ hs.1]
  exact F.intersection τ ht.1 σ hs.1 c d hcn hdn heq z hzτ hcz

#print axioms Face.projected_cover
#print axioms Face.projected_ray_mem
end DouaiStar


