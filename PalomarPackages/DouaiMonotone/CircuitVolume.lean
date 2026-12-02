module
public import WeightedVolume
public import SupportHV
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {n:ℕ}

/-- Omitting any one vector in a full-dimensional affinely independent
balanced positive simplex of integral normals leaves an invertible square matrix. -/
theorem circuit_rows_det_nonzero (u:Fin (n+1)→Fin n→ℤ) (b:Fin (n+1)→ℝ)
    (hp:∀ i,0<b i) (hs:∑ i,b i=1)
    (hb:∀ j:Fin n,∑ i,b i*(u i j:ℝ)=0)
    (ha:AffineIndependent ℝ (fun i:Fin (n+1)=>fun j:Fin n=>(u i j:ℝ))) :
    Matrix.det (fun i:Fin n=>fun j:Fin n=>(u i.castSucc j:ℝ) : Matrix (Fin n) (Fin n) ℝ)≠0 := by
  intro hd
  obtain ⟨a,han,hez⟩:=Matrix.exists_vecMul_eq_zero_iff.mpr hd
  let c:Fin (n+1)→ℝ:=Fin.lastCases 0 a
  let T:ℝ:=∑ i,c i
  let w:Fin (n+1)→ℝ:=fun i=>c i-T*b i
  have hc:∀ i:Fin n,c i.castSucc=a i:=fun i=>Fin.lastCases_castSucc _
  have hcLast:c (Fin.last n)=0:=Fin.lastCases_last
  have hz:∀ j:Fin n,∑ i,c i*(u i j:ℝ)=0 := by
    intro j
    rw [Fin.sum_univ_castSucc]
    simp only [hc,hcLast,zero_mul,add_zero]
    exact congrFun hez j
  have hws:∑ i,w i=0 := by
    simp only [w,sum_sub_distrib,←mul_sum,hs,mul_one,T,sub_self]
  have hwv:(∑i:Fin (n+1),w i • (fun j:Fin n=>(u i j:ℝ)))=0 := by
    funext j
    rw [Finset.sum_apply]
    change (∑ i,w i*(u i j:ℝ))=0
    simp only [w,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,hz,hb,mul_zero,sub_zero]
  have hh:∀i,w i=0 := by
    apply (affineIndependent_iff_of_fintype ℝ _).mp ha w hws
    rw [Finset.weightedVSub_eq_linear_combination univ hws]
    exact hwv
  have hlast:=hh (Fin.last n)
  change c (Fin.last n)-T*b (Fin.last n)=0 at hlast
  rw [hcLast] at hlast
  have hT:T=0:=by nlinarith [hp (Fin.last n)]
  apply han
  funext i
  have h:=hh i.castSucc
  change c i.castSucc-T*b i.castSucc=0 at h
  rw [hc,hT,zero_mul,sub_zero] at h
  exact h

/-- Actual normalized volume bound from a full simplex circuit of
support normals. No volume estimate for an arbitrary lattice simplex
or presumed inequality about barycentric weights is needed. -/
theorem circuit_reflexive_volume (P:ReflexiveHV (Fin n))
    (u:Fin (n+1)→Fin n→ℤ) (b:Fin (n+1)→ℝ)
    (hu:∀ i,u i∈P.normals) (hp:∀ i,0<b i) (hs:∑ i,b i=1)
    (hb:∀ j:Fin n,∑ i,b i*(u i j:ℝ)=0)
    (ha:AffineIndependent ℝ (fun i:Fin (n+1)=>fun j:Fin n=>(u i j:ℝ))) :
    (n.factorial:ℝ)*(volume (bodyOn P.normals)).toReal≤
      (∏ i:Fin n,b i.castSucc)⁻¹ := by
  let A:Matrix (Fin n) (Fin n) ℤ:=fun i j=>u i.castSucc j
  let B:Matrix (Fin n) (Fin n) ℝ:=castMat A
  let F:(Fin n→ℝ)→ₗ[ℝ](Fin n→ℝ):=(-B).toLin'
  let K:=bodyOn P.normals
  let z:Fin n→ℝ:=fun _=>1
  let S:=F '' K
  let T:=(fun y=>z+y) '' S
  have hdet:B.det≠0:=circuit_rows_det_nonzero u b hp hs hb ha
  have hdA:A.det≠0:=by
    intro h
    apply hdet
    rw [show B.det=(A.det:ℝ) from cast_det_eq A,h,Int.cast_zero]
  have hdet1:1≤|LinearMap.det F|:=by
    rw [←LinearMap.det_toMatrix',show LinearMap.toMatrix' F=-B from LinearMap.toMatrix'_toLin' (-B),Matrix.det_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      show B.det=(A.det:ℝ) from cast_det_eq A]
    exact_mod_cast Int.one_le_abs hdA
  have hF (x:Fin n→ℝ) (i:Fin n) : F x i= - dotProduct (castVec (u i.castSucc)) x:=by
    change ((-B).mulVec x) i=_
    rw [Matrix.neg_mulVec]
    rfl
  have hbal (x:Fin n→ℝ) : ∑ i,b i*dotProduct (castVec (u i)) x=0 := by
    unfold dotProduct castVec
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,hb,zero_mul]
    simp
  have hsub:T⊆WeightedSimplex (fun i=>b i.castSucc) := by
    rintro y ⟨q,⟨x,hx,rfl⟩,rfl⟩
    constructor
    · intro i
      change 0≤1+F x i
      rw [hF,←sub_eq_add_neg]
      exact sub_nonneg.mpr (hx _ (hu i.castSucc))
    · have hsum:∑ i:Fin (n+1),b i*(1-dotProduct (castVec (u i)) x)=1 := by
        simp only [mul_sub,mul_one,sum_sub_distrib,hs,hbal,sub_zero]
      rw [Fin.sum_univ_castSucc] at hsum
      change (∑ i:Fin n,b i.castSucc*(1+F x i))≤1
      simp_rw [hF,←sub_eq_add_neg]
      have hn:0≤b (Fin.last n)*(1-dotProduct (castVec (u (Fin.last n))) x):=
        mul_nonneg (hp _).le (sub_nonneg.mpr (hx _ (hu _)))
      linarith
  have hK:IsCompact K:=hv_compact P
  have hS:IsCompact S:=hK.image F.continuous_of_finiteDimensional
  have hTpre:T=(fun y:Fin n→ℝ=>y+(-z))⁻¹' S := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      change z+q+ -z∈S
      rw [add_assoc,add_comm q,←add_assoc,add_neg_cancel,zero_add]
      exact hq
    · intro hy
      exact ⟨y+(-z),hy,by abel⟩
  have hTvol:volume T=volume S:=by
    rw [hTpre,measure_preimage_add_right]
  have hSvol:volume S=ENNReal.ofReal |LinearMap.det F| *volume K:=
    Measure.addHaar_image_linearMap volume F K
  have hvol:volume K≤volume (WeightedSimplex (fun i=>b i.castSucc)) := by
    calc
      _ = 1*volume K := by simp
      _ ≤ ENNReal.ofReal |LinearMap.det F| *volume K := by
        exact mul_le_mul_left (ENNReal.one_le_ofReal.mpr hdet1) _
      _ = volume T := by rw [hTvol,hSvol]
      _ ≤ _ := measure_mono hsub
  rw [weightedSimplex_volume _ (fun i=>hp i.castSucc)] at hvol
  have hfac:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  have hR:0≤(∏ i:Fin n,(b i.castSucc)⁻¹)/(n.factorial:ℝ):=div_nonneg (prod_nonneg (fun i _=>inv_nonneg.mpr (hp i.castSucc).le)) hfac.le
  have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hR] at hh
  change _* (volume K).toReal≤_
  rw [←Finset.prod_inv_distrib]
  simpa only [mul_comm] using (le_div_iff₀ hfac).mp hh

#print axioms circuit_reflexive_volume
end DouaiBarycentric
