module
public import BipyramidValid
public import Mathlib.Analysis.Convex.Combination
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open Finset
noncomputable section

def modelPolytope {d:ℕ}(V:Finset (Fin d→ℤ)):Set (Fin d→ℝ):=convexHull ℝ (raySet V)

theorem raySet_eq_range {d:ℕ}(V:Finset (Fin d→ℤ)):
    raySet V=Set.range (fun v:V=>fun j=>(v.val j:ℝ)):=by
  ext x
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨⟨v,hv⟩,funext fun j=>(h j).symm⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,fun _=>rfl⟩

theorem actual_cone_slice {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (hV:∀v∈V,v height=1)(z:Fin d→ℤ)(k:ℕ)(hk:0<k):
    (actualCone V z ∧ z height=(k:ℤ)) ↔
      ∃y∈modelPolytope V,(fun j=>(z j:ℝ))=(k:ℝ) • y:=by
  classical
  have hkr:(0:ℝ)<k:=by exact_mod_cast hk
  constructor
  · rintro ⟨⟨a,ha,hz⟩,hh⟩
    let y:Fin d→ℝ:=fun j=>(z j:ℝ)/k
    refine ⟨y,?_,?_⟩
    · rw [modelPolytope,raySet_eq_range]
      apply mem_convexHull_of_exists_fintype (fun v=>a v/(k:ℝ))
        (fun v:V=>fun j=>(v.val j:ℝ)) (fun v=>div_nonneg (ha v) hkr.le)
      · simp_rw [div_eq_mul_inv]
        rw [←Finset.sum_mul]
        have hs:=hz height
        rw [hh] at hs
        push_cast at hs
        have H:∀v:V,(v.val height:ℝ)=1:=by intro v;exact_mod_cast hV _ v.property
        simp only [H,mul_one] at hs
        rw [←hs,mul_inv_cancel₀ hkr.ne']
      · intro v
        exact Set.mem_range_self v
      · funext j
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        dsimp [y]
        rw [hz j,div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        ring
    · funext j
      change (z j:ℝ)=(k:ℝ)*((z j:ℝ)/(k:ℝ))
      field_simp
  · rintro ⟨y,hy,he⟩
    rw [modelPolytope,raySet_eq_range,convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s,w,hw,hs,hy⟩:=hy
    let a:V→ℝ:=fun v=>if v∈s then (k:ℝ)*w v else 0
    have ha:∀v,0≤a v:=by
      intro v
      dsimp [a]
      split_ifs with hv
      · exact mul_nonneg hkr.le (hw _ hv)
      · exact le_refl _
    have hsum:∑v,a v=(k:ℝ):=by
      unfold a
      rw [←sum_filter,←mul_sum]
      have heq:(Finset.univ.filter fun v:V=>v∈s)=s:=by ext x;simp
      change (k:ℝ)*∑ i∈(Finset.univ.filter fun v:V=>v∈s),w i=_
      rw [heq,hs,mul_one]
    have hz:∀j,(z j:ℝ)=∑v:V,a v*(v.val j:ℝ):=by
      intro j
      rw [←hy,Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
      have H:=congrFun he j
      simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply] at H
      unfold a
      simp_rw [ite_mul,zero_mul,mul_assoc]
      rw [←sum_filter,←mul_sum]
      have heq:(Finset.univ.filter fun v:V=>v∈s)=s:=by ext x;simp
      change _=(k:ℝ)*∑ i∈(Finset.univ.filter fun v:V=>v∈s),w i*(i.val j:ℝ)
      rw [heq]
      exact H
    refine ⟨⟨a,ha,hz⟩,?_⟩
    have H:=hz height
    have H1:∀v:V,(v.val height:ℝ)=1:=by intro v;exact_mod_cast hV _ v.property
    simp only [H1,mul_one,hsum] at H
    exact_mod_cast H

end
end ClarkeDilates
