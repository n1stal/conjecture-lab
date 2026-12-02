module
public import StarProj

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

theorem Face.starProj_injective {F : Fan I k} (R : Face I k F)
    {a b : I} (ha:a∈R.starRays) (hb:b∈R.starRays)
    (he:projZ (F.ray a)=projZ (F.ray b)) : a=b := by
  obtain ⟨hnb,σ,hσ,hbσ⟩ := R.starRay_mem.mp hb
  have haσ := R.projected_ray_mem hσ hbσ hbσ ha 1 0 (by norm_num) (by norm_num)
    (by simp [he,addR,scaleR])
  have hna := (R.starRay_mem.mp ha).1
  by_contra hne
  have hs := R.starCone_mem.mp hσ
  have hd := R.proj_det_unit hs.1 hs.2 hne haσ hbσ hna hnb
  rw [he,det_self] at hd
  norm_num at hd

theorem Face.projected_no_inner {F : Fan I k} (R : Face I k F)
    {σ:Finset I} (hσ:σ∈R.starCones) {a b z:I}
    (hab:a≠b) (hna:a∉R.rho) (hnb:b∉R.rho) (hσeq:σ=R.rho∪{a,b})
    (hz:z∈R.starRays) (α β:ℝ) (hα:0<α) (hβ:0<β)
    (hq : castRay (projZ (F.ray z))=
      addR (scaleR α (castRay (projZ (F.ray a)))) (scaleR β (castRay (projZ (F.ray b))))) :
    False := by
  have haσ : a∈σ := by rw [hσeq];simp
  have hbσ : b∈σ := by rw [hσeq];simp
  have hzσ := R.projected_ray_mem hσ haσ hbσ hz α β hα.le hβ.le hq
  rw [hσeq] at hzσ
  have hnz := (R.starRay_mem.mp hz).1
  have hcase : z=a∨z=b := by simpa [hnz] using hzσ
  have hs := R.starCone_mem.mp hσ
  have hd := R.proj_det_unit hs.1 hs.2 hab haσ hbσ hna hnb
  let A := castRay (projZ (F.ray a))
  let B := castRay (projZ (F.ray b))
  have hdet : detR A B=1∨detR A B= -1 := by
    change detR (castRay (projZ (F.ray a))) (castRay (projZ (F.ray b)))=1∨
      detR (castRay (projZ (F.ray a))) (castRay (projZ (F.ray b)))= -1 
    simp only [cast_det]
    rcases hd with h|h<;>simp [h]
  have hsame : ∀ u:RRay,detR u u=0 := by intro u;unfold detR;ring
  rcases hcase with rfl|rfl
  · have hh := congrArg (detR A) hq
    change detR A A=detR A (addR (scaleR α A) (scaleR β B)) at hh
    rw [hsame,detR_combo_left] at hh
    rcases hdet with h|h <;> rw [h] at hh <;> linarith
  · have hh := congrArg (fun x=>detR x B) hq
    change detR B B=detR (addR (scaleR α A) (scaleR β B)) B at hh
    rw [hsame,detR_combo_right] at hh
    rcases hdet with h|h <;> rw [h] at hh <;> linarith

def Face.toQRay {F : Fan I k} (R : Face I k F) (a : {i // i∈R.starRays}) : PrimitiveRay :=
  ⟨projZ (F.ray a.val),R.starRay_primitive a.property⟩

theorem Face.toQRay_injective {F : Fan I k} (R : Face I k F) :
    Function.Injective R.toQRay := by
  intro a b h
  exact Subtype.ext (R.starProj_injective a.property b.property (congrArg Subtype.val h))

noncomputable def Face.qRays {F : Fan I k} (R : Face I k F) : Finset PrimitiveRay :=
  R.starRays.attach.image R.toQRay

noncomputable def Face.qPairs {F : Fan I k} (R : Face I k F) :
    Finset ({i // i∈R.starRays}×{i // i∈R.starRays}) := by
  classical
  exact (R.starRays.attach.product R.starRays.attach).filter fun p=>
    (∃ σ∈R.starCones,σ=R.rho∪{p.1.val,p.2.val}) ∧
    det (projZ (F.ray p.1.val)) (projZ (F.ray p.2.val))=1

noncomputable def Face.qCones {F : Fan I k} (R : Face I k F) : Finset (PrimitiveRay×PrimitiveRay) :=
  R.qPairs.image fun p=>(R.toQRay p.1,R.toQRay p.2)

theorem Face.mem_qRays {F : Fan I k} (R : Face I k F) (a : {i // i∈R.starRays}) :
    R.toQRay a∈R.qRays := by simp [Face.qRays]

theorem Face.qRay_count {F : Fan I k} (R : Face I k F) : R.qRays.card=R.starRays.card := by
  classical
  rw [Face.qRays,card_image_of_injective _ R.toQRay_injective,card_attach]

theorem Face.qCone_mem {F : Fan I k} (R : Face I k F) (a b : {i // i∈R.starRays})
    (hσ : ∃ σ∈R.starCones,σ=R.rho∪{a.val,b.val})
    (hd : det (projZ (F.ray a.val)) (projZ (F.ray b.val))=1) :
    (R.toQRay a,R.toQRay b)∈R.qCones := by
  apply mem_image.mpr
  refine ⟨(a,b),?_,rfl⟩
  apply mem_filter.mpr
  exact ⟨by simp, hσ, hd⟩

theorem Face.qCone_data {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp : p∈R.qCones) :
    ∃ a b : {i // i∈R.starRays},p=(R.toQRay a,R.toQRay b) ∧
      (∃ σ∈R.starCones,σ=R.rho∪{a.val,b.val}) ∧
      det (projZ (F.ray a.val)) (projZ (F.ray b.val))=1 := by
  obtain ⟨q,hq,h⟩ := mem_image.mp hp
  have hh := mem_filter.mp (show q∈R.qPairs from hq)
  exact ⟨q.1,q.2,h.symm,hh.2.1,hh.2.2⟩

theorem Face.qCone_endpoints {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp : p∈R.qCones) : p.1∈R.qRays ∧ p.2∈R.qRays := by
  obtain ⟨a,b,rfl,hσ,hd⟩ := R.qCone_data hp
  exact ⟨R.mem_qRays a,R.mem_qRays b⟩

theorem Face.qCone_smooth {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp : p∈R.qCones) : det p.1.val p.2.val=1 := by
  obtain ⟨a,b,rfl,hσ,hd⟩ := R.qCone_data hp
  exact hd

theorem Face.qCone_no_ray {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp:p∈R.qCones) {z:PrimitiveRay} (hz:z∈R.qRays) :
    ¬∃ α β:ℝ,0<α ∧ 0<β ∧
      castRay z.val=addR (scaleR α (castRay p.1.val)) (scaleR β (castRay p.2.val)) := by
  obtain ⟨a,b,rfl,hσ,hd⟩ := R.qCone_data hp
  obtain ⟨zi,hzi,rfl⟩ := mem_image.mp hz
  obtain ⟨σ,hσ,hσeq⟩ := hσ
  have hna := (R.starRay_mem.mp a.property).1
  have hnb := (R.starRay_mem.mp b.property).1
  have hab : a.val≠b.val := by intro h;rw [h,det_self] at hd;norm_num at hd
  rintro ⟨α,β,hα,hβ,hq⟩
  exact R.projected_no_inner hσ hab hna hnb hσeq zi.property α β hα hβ hq

theorem Face.qCone_cover {F : Fan I k} (R : Face I k F) (x : RRay) :
    ∃ p∈R.qCones,∃ α β:ℝ,0≤α ∧ 0≤β ∧
      x=addR (scaleR α (castRay p.1.val)) (scaleR β (castRay p.2.val)) := by
  obtain ⟨σ,hσ,a,b,hab,hna,hnb,hσeq,α,β,hα,hβ,hx⟩ := R.projected_cover x
  have haσ : a∈σ := by rw [hσeq];simp
  have hbσ : b∈σ := by rw [hσeq];simp
  let a' : {i // i∈R.starRays} := ⟨a,R.extras_mem hσ haσ hna⟩
  let b' : {i // i∈R.starRays} := ⟨b,R.extras_mem hσ hbσ hnb⟩
  have hs := R.starCone_mem.mp hσ
  rcases R.proj_det_unit hs.1 hs.2 hab haσ hbσ hna hnb with hd|hd
  · exact ⟨(R.toQRay a',R.toQRay b'),R.qCone_mem a' b' ⟨σ,hσ,hσeq⟩ hd,α,β,hα,hβ,hx⟩
  · have hdet : det (projZ (F.ray b)) (projZ (F.ray a))=1 := by rw [det_antisymm,hd];decide
    have hσeq' : σ=R.rho∪{b,a} := by rw [hσeq,Finset.pair_comm]
    refine ⟨(R.toQRay b',R.toQRay a'),R.qCone_mem b' a' ⟨σ,hσ,hσeq'⟩ hdet,β,α,hβ,hα,?_⟩
    simpa [Face.toQRay,a',b',addR,add_comm] using hx

#print axioms Face.starProj_injective
#print axioms Face.qCone_cover
#print axioms Face.qCone_no_ray
end DouaiStar


