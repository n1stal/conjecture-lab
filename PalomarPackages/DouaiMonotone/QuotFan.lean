module
public import Quotient

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- A complete real fan with positively oriented unit cones has at least
three rays; this follows from coverage alone. -/
theorem complete_rays_three (rays : Finset PrimitiveRay) (cones : Finset (PrimitiveRay×PrimitiveRay))
    (hend : ∀ p∈cones,p.1∈rays ∧ p.2∈rays)
    (hd : ∀ p∈cones,det p.1.val p.2.val=1)
    (hc : ∀ x:RRay,x≠(0,0)→∃ p∈cones,∃ a b:ℝ,0≤a ∧ 0≤b ∧
      x=addR (scaleR a (castRay p.1.val)) (scaleR b (castRay p.2.val))) :
    3≤rays.card := by
  classical
  obtain ⟨p,hp,_,_,_,_,_⟩ := hc (1,0) (by norm_num)
  let u := p.1
  let v := p.2
  have huv : det u.val v.val=1 := hd p hp
  have hne : u≠v := by intro he;rw [he,det_self] at huv;norm_num at huv
  have he : ({u,v}:Finset PrimitiveRay)⊆rays := by
    intro a ha
    obtain h|h := mem_insert.mp ha
    · subst a; exact (hend p hp).1
    · simp only [mem_singleton] at h;subst a;exact (hend p hp).2
  by_contra! hcard
  have hcards : rays={u,v} := by
    symm
    apply eq_of_subset_of_card_le he
    rw [card_pair hne]
    omega
  let x : RRay := scaleR (-1) (castRay u.val)
  have hdx : detR x (castRay v.val)= -1 := by
    change detR (scaleR (-1) (castRay u.val)) (castRay v.val)= -1
    unfold scaleR detR
    have hh : detR (castRay u.val) (castRay v.val)=1 := by rw [cast_det,huv];norm_num
    unfold detR at hh
    simp
    linarith
  have hx : x≠(0,0) := by
    intro he
    rw [he] at hdx
    simp [detR] at hdx
  obtain ⟨q,hq,a,b,ha,hb,hqeq⟩ := hc x hx
  have hqa := (hend q hq).1
  have hqb := (hend q hq).2
  rw [hcards] at hqa hqb
  have ha' : q.1=u∨q.1=v := by simpa using hqa
  have hb' : q.2=u∨q.2=v := by simpa using hqb
  have hdetq := hd q hq
  have hpair : q=(u,v) := by
    rcases ha' with ha'|ha'<;>rcases hb' with hb'|hb'
    · rw [ha',hb',det_self] at hdetq;norm_num at hdetq
    · exact Prod.ext ha' hb'
    · rw [ha',hb',det_antisymm v.val u.val,huv] at hdetq;norm_num at hdetq
    · rw [ha',hb',det_self] at hdetq;norm_num at hdetq
  rw [hpair] at hqeq
  have hrel := congrArg (fun y=>detR y (castRay v.val)) hqeq
  change detR x (castRay v.val)=detR (addR (scaleR a (castRay u.val))
      (scaleR b (castRay v.val))) (castRay v.val) at hrel
  rw [hdx,detR_combo_right,cast_det,huv] at hrel
  norm_num at hrel
  linarith

/-- The star of a codimension-two face is a complete geometric smooth
rank-two fan in the quotient coordinates. All properties are derived
from the original finite complete smooth fan data. -/
noncomputable def Face.quotientFan {F : Fan I k} (R : Face I k F) : GeometricFan2 where
  rays := R.qRays
  cones := R.qCones
  three := complete_rays_three R.qRays R.qCones
    (fun _ h=>R.qCone_endpoints h) (fun _ h=>R.qCone_smooth h) (fun x _=>R.qCone_cover x)
  cone_endpoints := fun _ h=>R.qCone_endpoints h
  cone_smooth := fun _ h=>R.qCone_smooth h
  cone_no_ray := fun _ h _ hz=>R.qCone_no_ray h hz
  complete := fun x _=>R.qCone_cover x

#print axioms Face.quotientFan
end DouaiStar


