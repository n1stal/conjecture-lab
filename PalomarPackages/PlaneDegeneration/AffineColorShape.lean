module
public import AffineColor
public import Flag
@[expose] public section
namespace PlaneDeg.Plane
open Finset
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) (i : L) (c : P → Fin 3)

theorem affine_color_shape (hc:G.rainbowFree (some i) c) (hu:G.usesAll (some i) c) :
    G.colorShape (some i) c := by
  obtain ⟨e,he,hr⟩:=G.affine_color_extends i c hc
  have hue:G.usesAll none e:=by
    intro a
    obtain ⟨x,hx,hxa⟩:=hu a
    exact ⟨x,by simp, (he x hx).trans hxa⟩
  rcases G.projective_color_shape e hr hue with ⟨x,_,hx⟩|⟨l,_,a,ha⟩
  · obtain ⟨y,hy,hya⟩:=hu (e x)
    have hye:y∈G.colorClass none e (e x):=by simp [colorClass,(he y hy).trans hya]
    rw [hx] at hye
    have hyx:y=x:=Finset.mem_singleton.mp hye
    have hxV:x∈G.visible (some i):=hyx ▸ hy
    refine Or.inl ⟨x,hxV,?_⟩
    ext z
    simp only [colorClass,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,hzc⟩
      have hm:z∈G.colorClass none e (e x):=by
        simp [colorClass,he z hz,he x hxV,hzc]
      rw [hx] at hm
      exact Finset.mem_singleton.mp hm
    · intro h
      subst z
      exact ⟨hxV,rfl⟩
  · have hli:l≠i:=by
      intro h
      subst l
      have hother:∃ b:Fin 3,b≠a:=by
        fin_cases a
        · exact ⟨1,by decide⟩
        · exact ⟨0,by decide⟩
        · exact ⟨0,by decide⟩
      obtain ⟨b,hba⟩:=hother
      obtain ⟨x,hx,hxb⟩:=hu b
      have hmem:x∈G.visible none \ G.slice none i:=by
        simp [(G.mem_visible_some i x).mp hx]
      rw [←ha] at hmem
      have hxe:e x=a:=(Finset.mem_filter.mp hmem).2
      exact hba (hxb.symm.trans ((he x hx).symm.trans hxe))
    refine Or.inr ⟨l,(active_some i l).mpr hli,a,?_⟩
    ext x
    simp only [colorClass,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨hx,hxa⟩
      have hm:x∈G.colorClass none e a:=by simp [colorClass,he x hx,hxa]
      rw [ha] at hm
      exact ⟨hx,fun hs=>(Finset.mem_sdiff.mp hm).2 (by simpa using G.slice_pts hs)⟩
    · rintro ⟨hx,hxs⟩
      have hnot:x∉G.pts l:=fun hp=>hxs ((G.mem_slice).mpr ⟨hp,hx⟩)
      have hm:x∈G.visible none \ G.slice none l:=by simp [hnot]
      rw [←ha] at hm
      exact ⟨hx,(he x hx).symm.trans (Finset.mem_filter.mp hm).2⟩

theorem color_shape (inf:Option L) (hc:G.rainbowFree inf c) (hu:G.usesAll inf c) :
    G.colorShape inf c := by
  cases inf with
  | none => exact G.projective_color_shape c hc hu
  | some i => exact G.affine_color_shape i c hc hu

theorem color_theorem (inf:Option L) : G.ColorTheorem inf :=
  fun c hc hu=> G.color_shape c inf hc hu

#print axioms color_theorem
#print axioms affine_color_shape
#print axioms color_shape
end PlaneDeg.Plane
