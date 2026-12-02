module
public import Rebase

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- Every k-ray face of a maximal (k+2)-cone admits an integral basis
frame placing those k rays first. -/
theorem exists_adapted_frame (F : Fan I k) (rho : Finset I) (hcard : rho.card=k)
    (hcont : ∃ σ∈F.maxCones,rho⊆σ) :
    ∃ B : Frame F, univ.image (fun i:Fin k=>B.label (.inl i))=rho ∧ rho⊆B.sigma := by
  classical
  obtain ⟨σ,hσ,hρ⟩ := hcont
  let e : Fin k ≃ ↥rho := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hcard])).symm
  have hc : (σ\rho).card=2 := by rw [card_sdiff_of_subset hρ,F.card σ hσ,hcard];omega
  let f : Bool ≃ ↥(σ\rho) := Fintype.equivOfCardEq (by rw [Fintype.card_bool,Fintype.card_coe,hc])
  let lab : Coord k→I := Sum.elim (fun i=>(e i).val) (fun b=>(f b).val)
  have hinj : Function.Injective lab := by
    intro a b hab
    rcases a with a|a<;>rcases b with b|b
    · exact congrArg Sum.inl (e.injective (Subtype.ext hab))
    · have ha := (e a).property
      have hb := (mem_sdiff.mp (f b).property).2
      change (e a).val=(f b).val at hab
      rw [hab] at ha
      exact (hb ha).elim
    · have ha := (mem_sdiff.mp (f a).property).2
      have hb := (e b).property
      change (f a).val=(e b).val at hab
      rw [←hab] at hb
      exact (ha hb).elim
    · exact congrArg Sum.inr (f.injective (Subtype.ext hab))
  have him : univ.image lab=σ := by
    ext r
    constructor
    · intro hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      rcases j with i|b
      · exact hρ (e i).property
      · exact (mem_sdiff.mp (f b).property).1
    · intro hr
      by_cases hh:r∈rho
      · obtain ⟨i,hi⟩ := e.surjective ⟨r,hh⟩
        exact mem_image.mpr ⟨.inl i,mem_univ _,congrArg Subtype.val hi⟩
      · obtain ⟨b,hb⟩ := f.surjective ⟨r,mem_sdiff.mpr ⟨hr,hh⟩⟩
        exact mem_image.mpr ⟨.inr b,mem_univ _,congrArg Subtype.val hb⟩
  refine ⟨⟨σ,hσ,lab,hinj,him⟩,?_,hρ⟩
  ext r
  constructor
  · intro hr
    obtain ⟨i,_,hi⟩ := mem_image.mp hr
    change (e i).val=r at hi
    rw [←hi]
    exact (e i).property
  · intro hr
    obtain ⟨i,hi⟩ := e.surjective ⟨r,hr⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

noncomputable def Frame.adaptedFace {F : Fan I k} (B : Frame F) (rho : Finset I)
    (himg : univ.image (fun i:Fin k=>B.label (.inl i))=rho) (hρ : rho⊆B.sigma) :
    Face I k B.rebase where
  rho := rho
  base := fun i=>B.label (.inl i)
  base_inj := fun _ _ he=>Sum.inl.inj (B.label_inj he)
  base_range := himg
  base_ray := fun i=>B.label_newRay (.inl i)
  containing := ⟨B.sigma,B.present,hρ⟩

/-- Integer coordinate change carries any genuine wall-relation sum to
the same integral coefficients in the new basis. -/
theorem Frame.relation_forward {F : Fan I k} (B : Frame F)
    (a c : I) (wall : Finset I) (cf : I→ℤ)
    (he : ∀ j:Coord k,F.ray a j+F.ray c j=∑ r∈wall,cf r*F.ray r j) :
    ∀ j:Coord k,B.newRay a j+B.newRay c j=∑ r∈wall,cf r*B.newRay r j := by
  intro j
  unfold Frame.newRay Frame.forwardZ dotZ
  rw [← sum_add_distrib]
  calc
    _ = ∑ i,F.dual B.sigma (B.label j) i*(F.ray a i+F.ray c i) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ i,F.dual B.sigma (B.label j) i*(∑ r∈wall,cf r*F.ray r i) := by simp_rw [he]
    _ = ∑ r∈wall,cf r*∑ i,F.dual B.sigma (B.label j) i*F.ray r i := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro i _
      ring

theorem Face.qCone_of_indices {F : Fan I k} (R : Face I k F)
    (a b : {i // i∈R.starRays})
    (h : (R.toQRay a,R.toQRay b)∈R.qCones) :
    R.rho∪{a.val,b.val}∈R.starCones ∧
      det (projZ (F.ray a.val)) (projZ (F.ray b.val))=1 := by
  obtain ⟨a',b',he,hσ,hd⟩ := R.qCone_data h
  have ha : a=a' := R.toQRay_injective (congrArg Prod.fst he)
  have hb : b=b' := R.toQRay_injective (congrArg Prod.snd he)
  subst a';subst b'
  obtain ⟨σ,hσ,hσeq⟩ := hσ
  exact ⟨hσeq ▸ hσ,hd⟩

/-- Original all-dimensional star rays, before choosing any basis. -/
def originalStarRays (F : Fan I k) (rho : Finset I) : Finset I :=
  ((F.maxCones.filter (fun σ=>rho⊆σ)).biUnion id)\rho

/-- Integral relation for adjacent maximal cones sharing the wall
ρ∪{b}. The labels a,b,c are pairwise distinct and outside ρ. -/
def OriginalWallRelations (F : Fan I k) (rho : Finset I) (cf : I→I→ℤ) : Prop :=
  ∀ a b c:I,a∉rho → b∉rho → c∉rho →
    a≠b → b≠c → a≠c →
    rho∪{a,b}∈F.maxCones → rho∪{b,c}∈F.maxCones →
    ∀ j:Coord k,F.ray a j+F.ray c j=∑ r∈insert b rho,cf b r*F.ray r j

/-- Full codimension-two quotient-star identity for any complete
smooth finite lattice fan and any k-ray face in dimension k+2,
without an adapted-coordinate assumption. Coefficients come from
the actual integral wall relations of the original fan. -/
theorem quotient_star_wall_sum (F : Fan I k) (rho : Finset I) (hcard : rho.card=k)
    (hcont : ∃ σ∈F.maxCones,rho⊆σ) (cf : I→I→ℤ)
    (hcf : OriginalWallRelations F rho cf) :
    (∑ b∈originalStarRays F rho,cf b b)=3*((originalStarRays F rho).card:ℤ)-12 := by
  obtain ⟨B,himg,hρ⟩ := exists_adapted_frame F rho hcard hcont
  let R := B.adaptedFace rho himg hρ
  have hR : R.WallRelations cf := by
    intro a b c h1 h2
    have ha := (R.starRay_mem.mp a.property).1
    have hb := (R.starRay_mem.mp b.property).1
    have hc := (R.starRay_mem.mp c.property).1
    have hq1 := R.qCone_of_indices a b h1
    have hq2 := R.qCone_of_indices b c h2
    have hab : a.val≠b.val := by
      intro he
      rw [he,det_self] at hq1
      norm_num at hq1
    have hbc : b.val≠c.val := by
      intro he
      rw [he,det_self] at hq2
      norm_num at hq2
    have hac : a.val≠c.val := by
      intro he
      have hh := hq1.2
      rw [he,det_antisymm,hq2.2] at hh
      norm_num at hh
    have hσ := (R.starCone_mem.mp hq1.1).1
    have hτ := (R.starCone_mem.mp hq2.1).1
    exact B.relation_forward a.val c.val (insert b.val rho) (cf b.val)
      (hcf a.val b.val c.val ha hb hc hab hbc hac hσ hτ)
  exact R.wall_sum cf hR

#print axioms exists_adapted_frame
#print axioms quotient_star_wall_sum
end DouaiStar


