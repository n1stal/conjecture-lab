module
public import RealPhase

@[expose] public section
namespace DouaiRankTwo
open Finset

/-- Coordinate representation of an actual rank-two complete smooth fan.
Each cone is a pair of primitive lattice vectors with determinant one.
Its closed cone consists of nonnegative real combinations of the pair.
The fan face-intersection property implies no ray is a strictly
positive combination in an open maximal cone, and completeness says
all nonzero real vectors are in one of the closed cones. -/
structure GeometricFan2 where
  rays : Finset PrimitiveRay
  cones : Finset (PrimitiveRay × PrimitiveRay)
  three : 3≤rays.card
  cone_endpoints : ∀ k∈cones,k.1∈rays ∧ k.2∈rays
  cone_smooth : ∀ k∈cones,det k.1.val k.2.val=1
  cone_no_ray : ∀ k∈cones,∀ z∈rays,¬∃ a b : ℝ,0<a ∧ 0<b ∧
    castRay z.val=addR (scaleR a (castRay k.1.val)) (scaleR b (castRay k.2.val))
  complete : ∀ x : RRay,x≠(0,0) → ∃ k∈cones,∃ a b : ℝ,0≤a ∧ 0≤b ∧
    x=addR (scaleR a (castRay k.1.val)) (scaleR b (castRay k.2.val))

theorem cast_add_scale (u v : Ray) (a b : ℤ) :
    castRay (addRay (scaleRay a u) (scaleRay b v))=
      addR (scaleR (a:ℝ) (castRay u)) (scaleR (b:ℝ) (castRay v)) := by
  apply Prod.ext <;> simp [castRay,addRay,scaleRay,addR,scaleR]

theorem detR_combo_left (u v : RRay) (a b : ℝ) :
    detR u (addR (scaleR a u) (scaleR b v))=b*detR u v := by
  simp [detR,addR,scaleR]
  ring

theorem detR_combo_right (u v : RRay) (a b : ℝ) :
    detR (addR (scaleR a u) (scaleR b v)) v=a*detR u v := by
  simp [detR,addR,scaleR]
  ring

def intPhase (u : PrimitiveRay) : RealPhase :=
  (phaseOf u.val (primitive_ne_zero u.property)).toReal

theorem intPhase_ray (u : PrimitiveRay) : (intPhase u).ray=castRay u.val := by
  rw [intPhase,Phase.real_ray,phaseOf_ray]

theorem intPhase_key (u : PrimitiveRay) : (intPhase u).key=angleKey u.val := by
  rw [intPhase,Phase.real_key,angleKey,dite_eq_right (primitive_ne_zero u.property)]

/-- A geometric fan's actual cone coverage and exclusion of rays inside
maximal cones imply the exact angular sector encoding, without adding
any assumption about the curvature sum or about winding. -/
noncomputable def GeometricFan2.toAngular (F : GeometricFan2) : CompleteSmoothFan where
  rays := F.rays
  cones := F.cones
  three := F.three
  cone_endpoints := F.cone_endpoints
  cone_smooth := F.cone_smooth
  cone_no_ray := by
    intro k hk z hz hin
    let u := k.1
    let v := k.2
    have hdet := F.cone_smooth k hk
    change det u.val v.val=1 at hdet
    have hpos : 0<det u.val v.val := by rw [hdet];decide
    have ha := (angle_det (primitive_ne_zero u.property) (primitive_ne_zero v.property)).mp hpos
    have hab := (circular_arcs (angle_bounds (primitive_ne_zero u.property))
      (angle_bounds (primitive_ne_zero v.property)) (angle_bounds (primitive_ne_zero z.property)) ha).mp hin
    have huz := (angle_det (primitive_ne_zero u.property) (primitive_ne_zero z.property)).mpr hab.1
    have hzv := (angle_det (primitive_ne_zero z.property) (primitive_ne_zero v.property)).mpr hab.2
    have hcoord := congrArg castRay (basis_coordinates hdet z.val)
    rw [cast_add_scale] at hcoord
    exact F.cone_no_ray k hk z hz ⟨det z.val v.val,det u.val z.val,
      by exact_mod_cast hzv,by exact_mod_cast huz,hcoord.symm⟩
  complete := by
    intro t ht0 ht4
    obtain ⟨p,hp⟩ := phase_at_theta t ht0 ht4
    obtain ⟨k,hk,a,b,ha,hb,he⟩ := F.complete p.ray p.ne_zero
    let u := k.1
    let v := k.2
    let pu := intPhase u
    let pv := intPhase v
    have hur := intPhase_ray u
    have hvr := intPhase_ray v
    have huk := intPhase_key u
    have hvk := intPhase_key v
    have hd : detR pu.ray pv.ray=1 := by
      change detR (intPhase u).ray (intPhase v).ray=1
      rw [hur,hvr,cast_det]
      exact_mod_cast F.cone_smooth k hk
    have hcombo : p.ray=addR (scaleR a pu.ray) (scaleR b pv.ray) := by
      change p.ray=addR (scaleR a (intPhase u).ray) (scaleR b (intPhase v).ray)
      rw [hur,hvr]
      exact he
    by_cases hzeroa : a=0
    · have hposb : 0<b := by
        by_contra! hbad
        have hb0 : b=0 := by linarith
        apply p.ne_zero
        rw [hcombo,hzeroa,hb0]
        simp [addR,scaleR]
      have hscale : p.ray=scaleR b pv.ray := by
        rw [hcombo,hzeroa]
        simp [addR,scaleR]
      have hh := pv.key_of_positive_multiple p b hposb hscale
      left
      exact ⟨v,(F.cone_endpoints k hk).2,by rw [← hvk,← hh,hp]⟩
    · by_cases hzerob : b=0
      · have hposa : 0<a := lt_of_le_of_ne ha (Ne.symm hzeroa)
        have hscale : p.ray=scaleR a pu.ray := by
          rw [hcombo,hzerob]
          simp [addR,scaleR]
        have hh := pu.key_of_positive_multiple p a hposa hscale
        left
        exact ⟨u,(F.cone_endpoints k hk).1,by rw [← huk,← hh,hp]⟩
      · have hposa : 0<a := lt_of_le_of_ne ha (Ne.symm hzeroa)
        have hposb : 0<b := lt_of_le_of_ne hb (Ne.symm hzerob)
        have h1 : 0<detR pu.ray p.ray := by
          rw [hcombo,detR_combo_left,hd,mul_one]
          exact hposb
        have h2 : 0<detR p.ray pv.ray := by
          rw [hcombo,detR_combo_right,hd,mul_one]
          exact hposa
        have h0 : Arc pu.key pv.key := (real_phase_det_sign pu pv).mp (by rw [hd];norm_num)
        have hx := (circular_arcs pu.key_bounds pv.key_bounds p.key_bounds h0).mpr
           ⟨(real_phase_det_sign pu p).mp h1,(real_phase_det_sign p pv).mp h2⟩
        right
        refine ⟨k,hk,?_⟩
        change CircularBetween (angleKey u.val) (angleKey v.val) t
        rw [← huk,← hvk,← hp]
        exact hx

/-- Complete rank-two smooth fan identity, from actual cone coverage
in ℝ² and the geometric fan ray-exclusion property. -/
theorem geometric_rank_two_identity (F : GeometricFan2) :
    cycleCurvature (F.toAngular.sorted.map Subtype.val)=3*(F.rays.card:ℤ)-12 :=
  complete_smooth_fan_identity F.toAngular

#print axioms GeometricFan2.toAngular
#print axioms geometric_rank_two_identity
end DouaiRankTwo


