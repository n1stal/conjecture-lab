module
public import CircuitCoverage
public import CircuitVolume

@[expose] public section
namespace DouaiBarycentric
open DouaiSharp DouaiStellar DouaiStar Matrix Finset Set MeasureTheory Classical
variable {n:ℕ}

/-- Every real vector lies in the linear span of the actual integral normals,
since a small rescaling lies in their convex hull. -/
theorem normal_span_top (P:ReflexiveHV (Fin n)):
    Submodule.span ℝ ((P.normals.image castVec:Set (Fin n→ℝ)))=⊤:=by
  let A:=P.normals.image castVec
  let L:=Submodule.span ℝ (A:Set (Fin n→ℝ))
  apply top_unique
  intro y _
  let M:ℝ:=1+∑v∈P.vertices,|scalar y (castVec v)|
  have hM:0<M:=by dsimp [M]; positivity
  have hp:M⁻¹ • y∈polarBodyFin P:=by
    intro x hx
    obtain ⟨c,hc,hs⟩:=P.hv x hx
    rw [scalar_left_smul_fin,←hc.2,scalar_rep,mul_sum]
    calc
      _ ≤ ∑v∈P.vertices,c v:=by
        apply sum_le_sum; intro v hv
        have hb: scalar y (castVec v)≤M:=by
          dsimp only [M]
          linarith [single_le_sum (f:=fun v=>|scalar y (castVec v)|) (fun _ _=>abs_nonneg _) hv,
            le_abs_self (scalar y (castVec v))]
        have hi:M⁻¹*scalar y (castVec v)≤1:=by
          rw [←div_eq_inv_mul]
          exact (div_le_iff₀ hM).mpr (by simpa using hb)
        calc
          _=c v*(M⁻¹*scalar y (castVec v)):=by ring
          _≤c v:=by simpa using mul_le_mul_of_nonneg_left hi (hc.1 v hv)
      _=1:=hs
  rw [polarBodyFin_convexHull] at hp
  have hsub:convexHull ℝ (A:Set (Fin n→ℝ))⊆L:=
    convexHull_min (Submodule.subset_span) L.convex
  have ht:=L.smul_mem M (hsub hp)
  simpa [L,A,smul_smul,hM.ne'] using ht

theorem normal_rows_invertible (P:ReflexiveHV (Fin n)):
    ∃ u:Fin n→Fin n→ℤ,(∀ i,u i∈P.normals)∧
      (Matrix.det (fun i j=>(u i j:ℝ):Matrix (Fin n) (Fin n) ℝ))≠0:=by
  let A: Set (Fin n→ℝ):=P.normals.image castVec
  have htop:Submodule.span ℝ A=⊤:=normal_span_top P
  have hh:=Submodule.exists_fun_fin_finrank_span_eq ℝ A
  rw [htop,finrank_top,Module.finrank_pi,Fintype.card_fin] at hh
  obtain ⟨f,hf,_,hind⟩:=hh
  have ex:∀i:Fin n,∃u∈P.normals,castVec u=f i:=by
    intro i
    exact mem_image.mp (hf i)
  choose u hu he using ex
  refine ⟨u,hu,?_⟩
  intro hz
  obtain ⟨a,ha,hez⟩:=Matrix.exists_vecMul_eq_zero_iff.mpr hz
  apply ha
  funext i
  apply Fintype.linearIndependent_iff.mp hind a _ i
  funext j
  have hj:=congrFun hez j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [←he]
  exact hj

theorem reflexive_normalized_volume_uniform (n:ℕ):
    ∃ Vmax:ℝ,∀P:ReflexiveHV (Fin n),
      (n.factorial:ℝ)*(volume (bodyOn P.normals)).toReal≤Vmax:=by
  obtain ⟨ε,hε,lower⟩:=normal_lower_uniform n
  let L:Fin n→ℝ:=fun _=> -1/ε
  let U:Fin n→ℝ:=fun _=>1
  have leLU:L≤U:=by intro i;dsimp [L,U];rw [neg_div];linarith [one_div_pos.mpr hε]
  refine ⟨(n.factorial:ℝ)*((1+1/ε)^n),?_⟩
  intro P
  obtain ⟨u,hu,hd⟩:=normal_rows_invertible P
  let A:Matrix (Fin n) (Fin n) ℤ:=u
  let B:Matrix (Fin n) (Fin n) ℝ:=castMat A
  let F:(Fin n→ℝ)→ₗ[ℝ](Fin n→ℝ):=B.toLin'
  let K:=bodyOn P.normals
  have hdet:B.det≠0:=hd
  have hdA:A.det≠0:=by
    intro h
    apply hdet
    rw [show B.det=(A.det:ℝ) from cast_det_eq A,h,Int.cast_zero]
  have hdet1:1≤|LinearMap.det F|:=by
    rw [←LinearMap.det_toMatrix',show LinearMap.toMatrix' F=B from LinearMap.toMatrix'_toLin' B,
      show B.det=(A.det:ℝ) from cast_det_eq A]
    exact_mod_cast Int.one_le_abs hdA
  have hsub:F '' K⊆Set.Icc L U:=by
    rintro y ⟨x,hx,rfl⟩
    constructor
    · intro i
      change -1/ε≤dotProduct (castVec (u i)) x
      exact lower P _ (hu i) x hx
    · intro i
      change dotProduct (castVec (u i)) x≤1
      exact hx _ (hu i)
  have hvol:volume K≤volume (Set.Icc L U):=by
    calc
      _=1*volume K:=by simp
      _≤ENNReal.ofReal |LinearMap.det F| * volume K:=mul_le_mul_left (ENNReal.one_le_ofReal.mpr hdet1) _
      _=volume (F '' K):=(Measure.addHaar_image_linearMap volume F K).symm
      _≤_:=measure_mono hsub
  have bound:(volume K).toReal≤(volume (Set.Icc L U)).toReal:=
    ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne hvol
  rw [Real.volume_Icc_pi_toReal leLU] at bound
  simp only [L,U,neg_div,sub_neg_eq_add,prod_const,card_univ,Fintype.card_fin] at bound
  exact mul_le_mul_of_nonneg_left bound (by positivity)

#print axioms reflexive_normalized_volume_uniform
end DouaiBarycentric
