module
public import SupportNormalized
public import WeightedVolume
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.Convex.Combination
@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
open scoped Pointwise
noncomputable section
variable {k:ℕ}

theorem lattice_simplex_det_ne (p:Fin (k+1)→Fin k→ℤ)
    (ha:AffineIndependent ℝ (fun i=>castVec (p i))) :
    (castMat (fun i:Fin k=>fun j:Fin k=>p i.castSucc j-p (Fin.last k) j)).det≠0 := by
  let A:Matrix (Fin k) (Fin k) ℤ:=fun i j=>p i.castSucc j-p (Fin.last k) j
  let B:=castMat A
  intro hd
  obtain ⟨a,han,hez⟩:=Matrix.exists_vecMul_eq_zero_iff.mpr hd
  let c:Fin (k+1)→ℝ:=Fin.lastCases (-∑ i,a i) a
  have hc:∀i:Fin k,c i.castSucc=a i:=fun i=>Fin.lastCases_castSucc _
  have hcl:c (Fin.last k)= -∑ i,a i:=Fin.lastCases_last
  have hsum:∑ i,c i=0:=by rw [Fin.sum_univ_castSucc];simp [hc,hcl]
  have hvec:(∑ i:Fin (k+1),c i • castVec (p i))=0 := by
    funext j
    rw [Finset.sum_apply,Fin.sum_univ_castSucc]
    simp only [hc,hcl,Pi.smul_apply,smul_eq_mul,castVec,Pi.zero_apply]
    have h:=congrFun hez j
    change (∑ i:Fin k,a i*((p i.castSucc j-p (Fin.last k) j:ℤ):ℝ))=0 at h
    push_cast at h
    simp_rw [mul_sub] at h
    rw [sum_sub_distrib,←sum_mul] at h
    linarith
  have hh:= (affineIndependent_iff_of_fintype ℝ _).mp ha c hsum
  rw [Finset.weightedVSub_eq_linear_combination univ hsum] at hh
  have he:=hh hvec
  apply han
  funext i
  change a i=0
  exact (hc i).symm.trans (he i.castSucc)

theorem lattice_simplex_volume_lower (K:Set (Fin k→ℝ)) (hK:Convex ℝ K)
    (hfinite:volume K≠⊤) (p:Fin (k+1)→Fin k→ℤ)
    (hp:∀i,castVec (p i)∈K)
    (ha:AffineIndependent ℝ (fun i=>castVec (p i))) :
    1≤(k.factorial:ℝ)*(volume K).toReal := by
  let A:Matrix (Fin k) (Fin k) ℤ:=fun i j=>p i.castSucc j-p (Fin.last k) j
  let B:=castMat A
  let F:(Fin k→ℝ)→ₗ[ℝ](Fin k→ℝ):=B.transpose.toLin'
  let z:Fin k→ℝ:=castVec (p (Fin.last k))
  let S:Set (Fin k→ℝ):=WeightedSimplex (fun _=>1)
  let T:=(fun x=>z+x) '' (F '' S)
  have hdet:B.det≠0:=lattice_simplex_det_ne p ha
  have hdA:A.det≠0:=by
    intro hh
    apply hdet
    rw [show B.det=(A.det:ℝ) from cast_det_eq A,hh,Int.cast_zero]
  have hdet1:1≤|LinearMap.det F|:=by
    rw [←LinearMap.det_toMatrix',show LinearMap.toMatrix' F=B.transpose from LinearMap.toMatrix'_toLin' _,det_transpose,
       show B.det=(A.det:ℝ) from cast_det_eq A]
    exact_mod_cast Int.one_le_abs hdA
  have hsub:T⊆K:=by
    rintro x ⟨y,⟨t,ht,rfl⟩,rfl⟩
    have ht0:∀ i,0≤t i:=ht.1
    have hts:∑ i,t i≤1:=by simpa [S,WeightedSimplex] using ht.2
    let c:Fin (k+1)→ℝ:=Fin.lastCases (1-∑ i,t i) t
    have hc:∀i:Fin k,c i.castSucc=t i:=fun i=>Fin.lastCases_castSucc _
    have hcl:c (Fin.last k)=1-∑ i,t i:=Fin.lastCases_last
    have hsum:∑i,c i=1:=by rw [Fin.sum_univ_castSucc];simp [hc,hcl]
    have hc0:∀i:Fin (k+1),0≤c i:=by
      intro i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · rw [hcl]
        linarith
      · rw [hc]
        exact ht0 j
    have hcomb:∑ i:Fin (k+1),c i • castVec (p i)∈K:=
      hK.sum_mem (fun i _=>hc0 i) hsum (fun i _=>hp i)
    have he:z+F t=∑ i:Fin (k+1),c i • castVec (p i):=by
      funext j
      rw [Finset.sum_apply,Fin.sum_univ_castSucc]
      change z j+∑ i:Fin k,((p i.castSucc j-p (Fin.last k) j:ℤ):ℝ)*t i=_
      simp only [hc,hcl,Pi.smul_apply,smul_eq_mul,castVec,z]
      push_cast
      simp_rw [sub_mul]
      rw [sum_sub_distrib,←mul_sum]
      have hs:(∑ i:Fin k,(p i.castSucc j:ℝ)*t i)=∑ i:Fin k,t i*(p i.castSucc j:ℝ):=by
        apply sum_congr rfl
        intro i _
        ring
      rw [hs]
      ring
    change z+F t∈K
    rw [he]
    exact hcomb
  have hTpre:T=(fun x:Fin k→ℝ=>x+(-z))⁻¹' (F '' S):=by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      change z+q+ -z∈F '' S
      rw [add_assoc,add_comm q,←add_assoc,add_neg_cancel,zero_add]
      exact hq
    · intro hx
      exact ⟨x+(-z),hx,by abel⟩
  have hTvol:volume T=volume (F '' S):=by rw [hTpre,measure_preimage_add_right]
  have hSvol:volume S=ENNReal.ofReal ((k.factorial:ℝ)⁻¹):=by
    rw [show S=WeightedSimplex (fun _=>1) from rfl,weightedSimplex_volume _ (fun _=>by norm_num)]
    simp [one_div]
  have hvol:ENNReal.ofReal ((k.factorial:ℝ)⁻¹)≤volume K:=by
    calc
      _=volume S:=hSvol.symm
      _≤ENNReal.ofReal |LinearMap.det F| * volume S:=by
        conv_lhs => rw [←one_mul (volume S)]
        exact mul_le_mul_left (ENNReal.one_le_ofReal.mpr hdet1) _
      _=volume T:=by rw [hTvol,Measure.addHaar_image_linearMap volume F S]
      _≤_:=measure_mono hsub
  have hreal:=ENNReal.toReal_mono hfinite hvol
  have hf:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hf.le)] at hreal
  have h := (div_le_iff₀ hf).mp (show 1/(k.factorial:ℝ)≤(volume K).toReal by simpa [one_div] using hreal)
  simpa [mul_comm] using h

#print axioms lattice_simplex_volume_lower
end
end DouaiBarycentric
