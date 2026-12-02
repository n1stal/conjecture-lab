module
public import QuotFan

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- Integral wall relation in original lattice coordinates. For a fixed
codim-2 face, b denotes the extra ray of the wall ρ∪{b}; a,c are the extra
rays of the neighboring maximal cones. -/
def Face.WallRelations {F : Fan I k} (R : Face I k F) (cf : I→I→ℤ) : Prop :=
  ∀ a b c : {i // i∈R.starRays},
      (R.toQRay a,R.toQRay b)∈R.qCones →
      (R.toQRay b,R.toQRay c)∈R.qCones →
      ∀ j:Coord k, F.ray a.val j+F.ray c.val j =
        ∑ r∈insert b.val R.rho, cf b.val r*F.ray r j

theorem Face.wall_projection {F : Fan I k} (R : Face I k F) (cf : I→I→ℤ)
    (hcf : R.WallRelations cf)
    (a b c : {i // i∈R.starRays})
    (h1 : (R.toQRay a,R.toQRay b)∈R.qCones)
    (h2 : (R.toQRay b,R.toQRay c)∈R.qCones) :
    addRay (R.toQRay a).val (R.toQRay c).val =
      scaleRay (cf b.val b.val) (R.toQRay b).val := by
  have hn := (R.starRay_mem.mp b.property).1
  have hzero (j:Bool) :
      (∑ r∈R.rho, cf b.val r*F.ray r (.inr j))=0 := by
    apply sum_eq_zero
    intro r hr
    have hz := R.proj_base_zero hr
    cases j
    · have hh := congrArg Prod.fst hz
      change F.ray r (.inr false)=0 at hh
      simp [hh]
    · have hh := congrArg Prod.snd hz
      change F.ray r (.inr true)=0 at hh
      simp [hh]
  apply Prod.ext
  · have hh := hcf a b c h1 h2 (.inr false)
    rw [sum_insert hn,hzero false,add_zero] at hh
    exact hh
  · have hh := hcf a b c h1 h2 (.inr true)
    rw [sum_insert hn,hzero true,add_zero] at hh
    exact hh

noncomputable def Face.qCoeff {F : Fan I k} (R : Face I k F) (cf : I→I→ℤ)
    (r : PrimitiveRay) : ℤ := by
  classical
  exact if h : ∃ i:{i // i∈R.starRays},R.toQRay i=r then
    let i := Classical.choose h
    cf i.val i.val else 0

theorem Face.qCoeff_ray {F : Fan I k} (R : Face I k F) (cf : I→I→ℤ)
    (a : {i // i∈R.starRays}) : R.qCoeff cf (R.toQRay a)=cf a.val a.val := by
  classical
  let h : ∃ i:{i // i∈R.starRays},R.toQRay i=R.toQRay a := ⟨a,rfl⟩
  unfold Face.qCoeff
  rw [dite_eq_left h]
  have he := R.toQRay_injective (Classical.choose_spec h)
  simp [he]

theorem Face.q_wall_relations {F : Fan I k} (R : Face I k F) (cf : I→I→ℤ)
    (hcf : R.WallRelations cf) :
    ∀ u v w : PrimitiveRay,(u,v)∈R.qCones → (v,w)∈R.qCones →
      addRay u.val w.val=scaleRay (R.qCoeff cf v) v.val := by
  intro u v w h1 h2
  obtain ⟨a,b,hab,_,_⟩ := R.qCone_data h1
  obtain ⟨c,d,hcd,_,_⟩ := R.qCone_data h2
  have hu : u=R.toQRay a := congrArg Prod.fst hab
  have hv : v=R.toQRay b := congrArg Prod.snd hab
  have hvc : v=R.toQRay c := congrArg Prod.fst hcd
  have hw : w=R.toQRay d := congrArg Prod.snd hcd
  have hbc : b=c := R.toQRay_injective (hv.symm.trans hvc)
  subst c
  rw [hu,hv] at h1
  rw [hv,hw] at h2
  rw [hu,hv,hw,R.qCoeff_ray]
  exact R.wall_projection cf hcf a b d h1 h2

/-- The quotient-star identity with coefficients taken from the original
all-dimensional smooth fan's integral wall relations. -/
theorem Face.wall_sum {F : Fan I k} (R : Face I k F) (cf : I→I→ℤ)
    (hcf : R.WallRelations cf) :
    (∑ b∈R.starRays, cf b b)=3*(R.starRays.card:ℤ)-12 := by
  classical
  have h := complete_fan_wall_sum R.quotientFan (R.qCoeff cf) (R.q_wall_relations cf hcf)
  change (∑ v∈R.qRays,R.qCoeff cf v)=3*(R.qRays.card:ℤ)-12 at h
  rw [R.qRay_count] at h
  unfold Face.qRays at h
  rw [sum_image (fun a _ b _ he=>R.toQRay_injective he)] at h
  simp only [R.qCoeff_ray] at h
  rw [sum_attach R.starRays (fun b=>cf b b)] at h
  exact h

#print axioms Face.wall_sum
end DouaiStar


