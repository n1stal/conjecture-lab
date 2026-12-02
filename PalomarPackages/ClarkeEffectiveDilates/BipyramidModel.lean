module
public import VeroneseActual
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open Finset
noncomputable section

def embedVec {d:ℕ}(z:Fin d→ℤ):Fin (d+1)→ℤ:=Fin.snoc z 0
def apexUp {d:ℕ}(v:Fin d→ℤ):Fin (d+1)→ℤ:=Fin.snoc v 1
def apexDown {d:ℕ}(v:Fin d→ℤ):Fin (d+1)→ℤ:=Fin.snoc v (-1)
def bipyramidVertices {d:ℕ}(V:Finset (Fin d→ℤ))(v u:Fin d→ℤ):Finset (Fin (d+1)→ℤ):=
  insert (apexUp v) (insert (apexDown u) (V.image embedVec))

theorem embedVec_inj {d:ℕ}:Function.Injective (embedVec (d:=d)):=by
  intro x y h
  funext j
  simpa [embedVec] using congrFun h j.castSucc

theorem apexUp_not_base {d:ℕ}(V:Finset (Fin d→ℤ))(v:Fin d→ℤ):
    apexUp v∉V.image embedVec:=by
  intro h
  obtain ⟨z,_,hz⟩:=mem_image.mp h
  have H:=congrFun hz (Fin.last d)
  norm_num [embedVec,apexUp] at H

theorem apexDown_not_base {d:ℕ}(V:Finset (Fin d→ℤ))(u:Fin d→ℤ):
    apexDown u∉V.image embedVec:=by
  intro h
  obtain ⟨z,_,hz⟩:=mem_image.mp h
  have H:=congrFun hz (Fin.last d)
  norm_num [embedVec,apexDown] at H

theorem apexUp_ne_down {d:ℕ}(v u:Fin d→ℤ):apexUp v≠apexDown u:=by
  intro h
  have H:=congrFun h (Fin.last d)
  norm_num [apexUp,apexDown] at H

theorem actualCone_alt {d:ℕ}(V:Finset (Fin d→ℤ))(z:Fin d→ℤ):
    actualCone V z ↔ ∃ a:(Fin d→ℤ)→ℝ,(∀v∈V,0≤a v) ∧
      ∀ j,(z j:ℝ)=∑ v∈V,a v*(v j:ℝ):=by
  classical
  constructor
  · rintro ⟨a,ha,hz⟩
    let b:(Fin d→ℤ)→ℝ:=fun v=>if hv:v∈V then a ⟨v,hv⟩ else 0
    refine ⟨b,?_,?_⟩
    · intro v hv
      simpa [b,hv] using ha ⟨v,hv⟩
    · intro j
      rw [←Finset.sum_attach]
      simpa [b] using hz j
  · rintro ⟨a,ha,hz⟩
    refine ⟨fun v=>a v.val,fun v=>ha _ v.property,?_⟩
    intro j
    rw [hz j]
    exact (Finset.sum_attach _ _).symm

/-- An exact decomposition of the cone over the twisted bipyramid by two
nonnegative apex coefficients and an arbitrary nonnegative base sum. -/
theorem bipyramid_cone_components {d:ℕ}(V:Finset (Fin d→ℤ))(v u z:Fin d→ℤ)(w:ℤ):
    actualCone (bipyramidVertices V v u) (Fin.snoc z w) ↔
      ∃ (a b:ℝ)(c:(Fin d→ℤ)→ℝ),0≤a ∧ 0≤b ∧
        (∀x∈V,0≤c x) ∧ (w:ℝ)=a-b ∧
        ∀ j,(z j:ℝ)=a*(v j:ℝ)+b*(u j:ℝ)+∑x∈V,c x*(x j:ℝ):=by
  classical
  have hup' : apexUp v∉insert (apexDown u) (V.image embedVec) := by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact apexUp_ne_down v u h
    · exact apexUp_not_base V v h
  rw [actualCone_alt]
  constructor
  · rintro ⟨f,hf,hz⟩
    refine ⟨f (apexUp v),f (apexDown u),fun x=>f (embedVec x),?_,?_,?_,?_,?_⟩
    · exact hf _ (by simp [bipyramidVertices])
    · exact hf _ (by simp [bipyramidVertices])
    · intro x hx
      exact hf _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))))
    · have h:=hz (Fin.last d)
      rw [bipyramidVertices,Finset.sum_insert hup',
          Finset.sum_insert (apexDown_not_base V u),Finset.sum_image embedVec_inj.injOn] at h
      simpa [embedVec,apexUp,apexDown,sub_eq_add_neg] using h
    · intro j
      have h:=hz j.castSucc
      rw [bipyramidVertices,Finset.sum_insert hup',
          Finset.sum_insert (apexDown_not_base V u),Finset.sum_image embedVec_inj.injOn] at h
      simpa [embedVec,apexUp,apexDown,add_assoc] using h
  · rintro ⟨a,b,c,ha,hb,hc,hw,hz⟩
    let f:(Fin (d+1)→ℤ)→ℝ:=fun x=>if x=apexUp v then a else if x=apexDown u then b else c (Fin.init x)
    have hup:f (apexUp v)=a:=by simp [f]
    have hdown:f (apexDown u)=b:=by simp [f,(apexUp_ne_down v u).symm]
    have hbase (x:Fin d→ℤ):f (embedVec x)=c x:=by
      have h1:embedVec x≠apexUp v:=by
        intro h
        have H:=congrFun h (Fin.last d)
        norm_num [embedVec,apexUp] at H
      have h2:embedVec x≠apexDown u:=by
        intro h
        have H:=congrFun h (Fin.last d)
        norm_num [embedVec,apexDown] at H
      change (if embedVec x=apexUp v then a else if embedVec x=apexDown u then b else c (Fin.init (embedVec x)))=c x
      rw [ite_eq_right h1,ite_eq_right h2]
      simp [embedVec]
    refine ⟨f,?_,?_⟩
    · intro x hx
      rw [bipyramidVertices,Finset.mem_insert,Finset.mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · rwa [hup]
      · rwa [hdown]
      · obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
        rw [hbase]
        exact hc _ hy
    · intro j
      rw [bipyramidVertices,Finset.sum_insert hup',
          Finset.sum_insert (apexDown_not_base V u),Finset.sum_image embedVec_inj.injOn,hup,hdown]
      simp_rw [hbase]
      refine Fin.lastCases ?_ (fun i=>?_) j
      · simpa [embedVec,apexUp,apexDown,sub_eq_add_neg] using hw
      · simpa [embedVec,apexUp,apexDown,add_assoc] using hz i

end
end ClarkeDilates
