module
public import RidgeQuant
@[expose] public section
namespace DouaiSharp
open DouaiStellar DouaiStar DouaiBarycentric MeasureTheory Set ENNReal Finset Matrix Classical
open scoped Pointwise
noncomputable section
variable {k:ℕ}

lemma ridgeSection_convex (A:Finset (Fin (k+2)→ℤ)) (g:(Fin (k+2)→ℝ)≃ₗ[ℝ]RC k) :
    Convex ℝ (ridgeSection g A) := by
  intro x hx y hy a b ha hb hab
  change g.symm (1,1,a • x+b • y)∈bodyOn A
  have he:((1,1,a • x+b • y):RC k)=a • ((1,1,x):RC k)+b • ((1,1,y):RC k):=by
    ext i <;> simp [hab]
  rw [he,map_add,map_smul,map_smul]
  intro u hu
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have h1:=hx u hu
  have h2:=hy u hu
  nlinarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb]

lemma ridgeSection_finite (A:Finset (Fin (k+2)→ℤ)) (g:(Fin (k+2)→ℝ)≃ₗ[ℝ]RC k)
    (hc:IsCompact (bodyOn A)) : volume (ridgeSection g A)≠⊤ := by
  let f: (Fin (k+2)→ℝ)→Fin k→ℝ:=fun x=>(g x).2.2
  have hf:Continuous f:=continuous_snd.comp (continuous_snd.comp g.toLinearMap.continuous_of_finiteDimensional)
  have hK:IsCompact (f '' bodyOn A):=hc.image hf
  have hsub:ridgeSection g A⊆f '' bodyOn A:=by
    intro y hy
    refine ⟨g.symm (1,1,y),hy,?_⟩
    simp [f]
  exact ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hsub)

lemma affineIndependent_ridge_tail (p:Fin (k+1)→Fin (k+2)→ℤ)
    (q:Fin (k+1)→Fin k→ℤ)
    (g:(Fin (k+2)→ℝ)≃ₗ[ℝ]RC k)
    (hcoords:∀i,g (castVec (p i))=(1,1,castVec (q i)))
    (ha:AffineIndependent ℝ (fun i=>castVec (p i))) :
    AffineIndependent ℝ (fun i=>castVec (q i)) := by
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro c hc hq
  rw [Finset.weightedVSub_eq_linear_combination univ hc] at hq
  apply (affineIndependent_iff_of_fintype ℝ _).mp ha c hc
  rw [Finset.weightedVSub_eq_linear_combination univ hc]
  apply g.injective
  rw [map_sum,map_zero]
  simp_rw [map_smul,hcoords]
  let f1:RC k→ₗ[ℝ]ℝ:=LinearMap.fst ℝ ℝ (ℝ×(Fin k→ℝ))
  let f2:RC k→ₗ[ℝ]ℝ:=(LinearMap.fst ℝ ℝ (Fin k→ℝ)).comp (LinearMap.snd ℝ ℝ (ℝ×(Fin k→ℝ)))
  let f3:RC k→ₗ[ℝ](Fin k→ℝ):=(LinearMap.snd ℝ ℝ (Fin k→ℝ)).comp (LinearMap.snd ℝ ℝ (ℝ×(Fin k→ℝ)))
  apply Prod.ext
  · change f1 (∑ i:Fin (k+1), c i • ((1,1,castVec (q i)):RC k))=0
    rw [map_sum]
    simp_rw [map_smul]
    change (∑i:Fin (k+1),c i*1)=0
    simpa using hc
  · apply Prod.ext
    · change f2 (∑ i:Fin (k+1), c i • ((1,1,castVec (q i)):RC k))=0
      rw [map_sum]
      simp_rw [map_smul]
      change (∑i:Fin (k+1),c i*1)=0
      simpa using hc
    · change f3 (∑ i:Fin (k+1), c i • ((1,1,castVec (q i)):RC k))=0
      rw [map_sum]
      simp_rw [map_smul]
      exact hq

/-- An integral affine simplex contained in a common ridge gives a full
normalized codimension-two volume bound. No triangulation or volume lower-bound hypothesis. -/
theorem ridgeMatrix_lattice_lower (P:ReflexiveHV (Fin (k+2))) (A:Finset (Fin (k+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals)
    (exp:∀u∈A,exposedAt A u)
    {u z:Fin (k+2)→ℤ} (hu:u∈A) (hz:z∈A) (hne:u≠z)
    (p:Fin (k+1)→Fin (k+2)→ℤ)
    (hp:∀i,p i∈P.vertices)
    (hpu:∀i,dotProduct u (p i)=1) (hpz:∀i,dotProduct z (p i)=1)
    (ha:AffineIndependent ℝ (fun i=>castVec (p i))) :
    1≤ridgeMatrix A u z*(latticeLength u z:ℝ)*((k+2).factorial:ℝ)*HVolume A (fun _=>1) := by
  have hcompact:IsCompact (bodyOn A):=same ▸ hv_compact P
  obtain ⟨e,hcoord,hjac⟩:=exists_measured_ridge_chart u z (p (Fin.last k)) hne (hpu _) (hpz _)
  have hL:0<(latticeLength u z:ℝ):=by exact_mod_cast length_pos hne
  let g:=trueChart e (latticeLength u z:ℝ) hL.ne'
  have gu:∀x,(g x).1=dotProduct (castVec u) x:=fun x=>(hcoord x).1
  have gz:∀x,(g x).2.1=dotProduct (castVec z) x:=fun x=>(hcoord x).2
  let q:Fin (k+1)→Fin k→ℤ:=fun i=>(e (p i)).2.2
  have hcoords (i:Fin (k+1)) : g (castVec (p i))=(1,1,castVec (q i)):=by
    have h1:dotProduct (castVec u) (castVec (p i))=1:=by
      change (∑j,(u j:ℝ)*(p i j:ℝ))=1
      exact_mod_cast hpu i
    have h2:dotProduct (castVec z) (castVec (p i))=1:=by
      change (∑j,(z j:ℝ)*(p i j:ℝ))=1
      exact_mod_cast hpz i
    apply Prod.ext
    · exact (gu _).trans h1
    · apply Prod.ext
      · exact (gz _).trans h2
      · change (heightShear _ (productRealExtend e (fun j=>(p i j:ℝ)))).2.2=_
        rw [productRealExtend_cast]
        rfl
  have hq:∀i,castVec (q i)∈ridgeSection g A:=by
    intro i
    change g.symm (1,1,castVec (q i))∈bodyOn A
    rw [←hcoords i,g.symm_apply_apply]
    intro v hv
    exact P.vertex_bound v (sub hv) (p i) (hp i)
  have hAI:=affineIndependent_ridge_tail p q g hcoords ha
  have hvol:=lattice_simplex_volume_lower (ridgeSection g A)
    (ridgeSection_convex A g) (ridgeSection_finite A g hcompact) q hq hAI
  have hsec:=sec_from_chart A u z hu hz hne hcompact exp g gu gz _ (inv_pos.mpr hL) hjac
  obtain ⟨harea,hridge⟩:=scale_pos A hcompact
  have hV:0<HVolume A (fun _=>1):=volume_base_pos A hcompact
  have hfact:((k+2).factorial:ℝ)=((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ)*(k.factorial:ℝ):=by
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  have he:ridgeMatrix A u z*(latticeLength u z:ℝ)*((k+2).factorial:ℝ)*HVolume A (fun _=>1)=
      (k.factorial:ℝ)*(volume (ridgeSection g A)).toReal := by
    rw [ridgeMatrix,hessianEntry,ite_eq_right hne.symm,hsec,hfact]
    unfold ridgeScale areaScale
    field_simp [hL.ne',hV.ne']
  rw [he]
  exact hvol

#print axioms ridgeMatrix_lattice_lower
end
end DouaiSharp
