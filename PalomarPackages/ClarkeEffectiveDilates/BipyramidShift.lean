module
public import BipyramidModel
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open Finset
noncomputable section

def bipyramidShift {d:ℕ} (v u:Fin d→ℤ) (w:ℤ) (j:Fin d):ℤ :=
  if 0≤w then w*v j else (-w)*u j

theorem shift_cast {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (hv:v∈V)
    (hu:u∈V) (z:Fin d→ℤ) (w:ℤ):
    actualCone (bipyramidVertices V v u) (Fin.snoc z w) ↔
      actualCone V (fun j=>z j-bipyramidShift v u w j):=by
  classical
  rw [bipyramid_cone_components,actualCone_alt]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hw,hz⟩
    by_cases h:0≤w
    · refine ⟨fun x=>c x+(if x=v then b else 0)+(if x=u then b else 0),?_,?_⟩
      · intro x hx
        have H:=hc x hx
        dsimp only
        split_ifs <;> linarith
      · intro j
        simp only [bipyramidShift,h,ite_true,Int.cast_sub,Int.cast_mul]
        rw [hz j,hw]
        simp_rw [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
        rw [Finset.sum_ite_eq' V v,Finset.sum_ite_eq' V u]
        simp only [hv,hu,ite_true]
        ring
    · refine ⟨fun x=>c x+(if x=v then a else 0)+(if x=u then a else 0),?_,?_⟩
      · intro x hx
        have H:=hc x hx
        dsimp only
        split_ifs <;> linarith
      · intro j
        simp only [bipyramidShift,h,ite_false,Int.cast_sub,Int.cast_mul,Int.cast_neg]
        rw [hz j,hw]
        simp_rw [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
        rw [Finset.sum_ite_eq' V v,Finset.sum_ite_eq' V u]
        simp only [hv,hu,ite_true]
        ring
  · rintro ⟨c,hc,hz⟩
    by_cases h:0≤w
    · refine ⟨(w:ℝ),0,c,by exact_mod_cast h,le_refl _,hc,by ring,?_⟩
      intro j
      have hh:=hz j
      simp only [bipyramidShift,h,ite_true,Int.cast_sub,Int.cast_mul] at hh
      linarith
    · refine ⟨0,-(w:ℝ),c,le_refl _,by exact_mod_cast neg_nonneg.mpr (le_of_not_ge h),hc,by ring,?_⟩
      intro j
      have hh:=hz j
      simp only [bipyramidShift,h,ite_false,Int.cast_sub,Int.cast_mul,Int.cast_neg] at hh
      linarith

theorem bipyramid_heights {d:ℕ} (V:Finset (Fin d→ℤ)) (v u:Fin d→ℤ) (height:Fin d)
    (hv:v∈V) (hu:u∈V) (hV:∀x∈V,x height=1):
    ∀x∈bipyramidVertices V v u,x height.castSucc=1:=by
  classical
  intro x hx
  rw [bipyramidVertices,Finset.mem_insert,Finset.mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · simpa [apexUp] using hV _ hv
  · simpa [apexDown] using hV _ hu
  · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    simpa [embedVec] using hV _ hy

theorem actualCone_nonneg_height {d:ℕ} (V:Finset (Fin d→ℤ)) (height:Fin d)
    (hV:∀x∈V,x height=1) (z:Fin d→ℤ) (hz:actualCone V z):0≤z height:=by
  obtain ⟨c,hc,h⟩:= (actualCone_alt V z).mp hz
  have hh:=h height
  have hs:∑x∈V,c x*(x height:ℝ)≥0:=by
    apply Finset.sum_nonneg
    intro x hx
    rw [hV _ hx]
    simpa using hc _ hx
  exact_mod_cast (hh ▸ hs)

theorem shift_height {d:ℕ} (v u:Fin d→ℤ) (height:Fin d)
    (hv:v height=1) (hu:u height=1) (w:ℤ):
    bipyramidShift v u w height=(w.natAbs:ℤ):=by
  unfold bipyramidShift
  rw [hv,hu,mul_one,mul_one,Int.natCast_natAbs]
  by_cases h:0≤w
  · simp [h,abs_of_nonneg h]
  · simp [h,abs_of_neg (lt_of_not_ge h)]

end
end ClarkeDilates
