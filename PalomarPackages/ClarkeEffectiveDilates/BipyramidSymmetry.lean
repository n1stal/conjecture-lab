module
public import BipyramidShift
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.RankNullity
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def extendMatrix {d:ℕ} {R:Type*} [Ring R] (M:Matrix (Fin d) (Fin d) R):
    Matrix (Fin (d+1)) (Fin (d+1)) R :=
  fun i j=>Fin.lastCases (Fin.lastCases (-1) (fun _=>0) j)
    (fun i=>Fin.lastCases 0 (fun j=>M i j) j) i

theorem extendMatrix_action {d:ℕ} {R:Type*} [CommRing R]
    (M:Matrix (Fin d) (Fin d) R) (z:Fin d→R) (w:R):
    (extendMatrix M).mulVec (Fin.snoc z w)=Fin.snoc (M.mulVec z) (-w):=by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [Matrix.mulVec,dotProduct,extendMatrix,Fin.sum_univ_castSucc]
  · simp [Matrix.mulVec,dotProduct,extendMatrix,Fin.sum_univ_castSucc]

theorem extendMatrix_cast {d:ℕ} (M:Matrix (Fin d) (Fin d) ℤ):
    (extendMatrix M).map (fun x:ℤ=>(x:ℝ))=extendMatrix (M.map (fun x:ℤ=>(x:ℝ))):=by
  ext i j
  refine Fin.lastCases ?_ (fun a=>?_) i
  · refine Fin.lastCases ?_ (fun b=>?_) j <;> simp [extendMatrix]
  · refine Fin.lastCases ?_ (fun b=>?_) j <;> simp [extendMatrix]

theorem extendMatrix_involutive {d:ℕ} (σ:Matrix (Fin d) (Fin d) ℤ)
    (h:σ*σ=1):(extendMatrix σ)*(extendMatrix σ)=1:=by
  ext i j
  refine Fin.lastCases ?_ (fun a=>?_) i
  · refine Fin.lastCases ?_ (fun b=>?_) j
    · simp [Matrix.mul_apply,extendMatrix,Fin.sum_univ_castSucc]
    · simp [Matrix.mul_apply,extendMatrix,Fin.sum_univ_castSucc,
         Ne.symm (Fin.castSucc_ne_last b)]
  · refine Fin.lastCases ?_ (fun b=>?_) j
    · simp [Matrix.mul_apply,extendMatrix,Fin.sum_univ_castSucc]
    · have H:=congrFun (congrFun h a) b
      simpa [Matrix.mul_apply,extendMatrix,Fin.sum_univ_castSucc,Matrix.one_apply] using H

theorem extendMatrix_height {d:ℕ} (σ:Matrix (Fin d) (Fin d) ℤ) (height:Fin d)
    (h:∀z,(σ.mulVec z) height=z height) (z:Fin (d+1)→ℤ):
    ((extendMatrix σ).mulVec z) height.castSucc=z height.castSucc:=by
  rw [←Fin.snoc_init_self z,extendMatrix_action]
  simp [h]

theorem extendMatrix_stable {d:ℕ} (V:Finset (Fin d→ℤ)) (v:Fin d→ℤ)
    (σ:Matrix (Fin d) (Fin d) ℤ) (_hv:v∈V) (hσ:σ*σ=1)
    (h:∀x∈V,σ.mulVec x∈V):
    ∀x∈bipyramidVertices V v (σ.mulVec v),
      (extendMatrix σ).mulVec x∈bipyramidVertices V v (σ.mulVec v):=by
  classical
  have h2:σ.mulVec (σ.mulVec v)=v:=by rw [Matrix.mulVec_mulVec,hσ,Matrix.one_mulVec]
  intro x hx
  rw [bipyramidVertices,Finset.mem_insert,Finset.mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · rw [apexUp,extendMatrix_action]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
  · rw [apexDown,extendMatrix_action,h2,neg_neg]
    exact Finset.mem_insert_self _ _
  · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    rw [embedVec,extendMatrix_action,neg_zero]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨σ.mulVec y,h _ hy,rfl⟩))))

theorem bipyramid_fixed_zero {d:ℕ} (σ:Matrix (Fin d) (Fin d) ℤ) (z:Fin (d+1)→ℤ):
    (extendMatrix σ).mulVec z=z ↔ z (Fin.last d)=0 ∧ σ.mulVec (Fin.init z)=Fin.init z:=by
  have A:(extendMatrix σ).mulVec z=Fin.snoc (σ.mulVec (Fin.init z)) (-z (Fin.last d)):=by
    calc
      _ = (extendMatrix σ).mulVec (Fin.snoc (Fin.init z) (z (Fin.last d))) :=
        congrArg _ (Fin.snoc_init_self z).symm
      _ = _ := extendMatrix_action _ _ _
  rw [A]
  constructor
  · intro h
    have H:=congrFun h (Fin.last d)
    rw [Fin.snoc_last] at H
    refine ⟨by omega,?_⟩
    funext j
    have hh:=congrFun h j.castSucc
    change σ.mulVec (Fin.init z) j=z j.castSucc
    simpa using hh
  · rintro ⟨hw,hz⟩
    rw [hz,hw,neg_zero]
    simpa [hw] using Fin.snoc_init_self z

def bipyramidFixedEmbed {d:ℕ} (V:Finset (Fin d→ℤ)) (v:Fin d→ℤ) (height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ) (hv:v∈V) (hu:σ.mulVec v∈V) (k:ℕ)
    (x:fixedAt V height σ k):
    fixedAt (bipyramidVertices V v (σ.mulVec v)) height.castSucc (extendMatrix σ) k:=
  ⟨⟨embedVec x.val.val,by
      constructor
      · apply (shift_cast V v (σ.mulVec v) hv hu x.val.val 0).mpr
        simpa [bipyramidShift] using x.val.property.1
      · simpa [embedVec] using x.val.property.2⟩,by
    change (extendMatrix σ).mulVec (embedVec x.val.val)=embedVec x.val.val
    rw [embedVec,extendMatrix_action,x.property,neg_zero]⟩

theorem bipyramidFixedEmbed_bij {d:ℕ} (V:Finset (Fin d→ℤ)) (v:Fin d→ℤ) (height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ) (hv:v∈V) (hu:σ.mulVec v∈V) (k:ℕ):
    Function.Bijective (bipyramidFixedEmbed V v height σ hv hu k):=by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact embedVec_inj (congrArg (fun z=>z.val.val) h)
  · intro x
    have ⟨hw,hz⟩:=(bipyramid_fixed_zero σ x.val.val).mp x.property
    have hc:actualCone V (Fin.init x.val.val):=by
      have H:actualCone (bipyramidVertices V v (σ.mulVec v)) (Fin.snoc (Fin.init x.val.val) 0):=by
        rw [←hw,Fin.snoc_init_self];exact x.val.property.1
      simpa [bipyramidShift] using (shift_cast V v (σ.mulVec v) hv hu _ 0).mp H
    refine ⟨⟨⟨Fin.init x.val.val,hc,?_⟩,hz⟩,?_⟩
    · exact x.val.property.2
    · apply Subtype.ext
      apply Subtype.ext
      change Fin.snoc (Fin.init x.val.val) 0=x.val.val
      rw [←hw,Fin.snoc_init_self]

theorem bipyramid_fixed_series {d:ℕ} (V:Finset (Fin d→ℤ)) (v:Fin d→ℤ) (height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ) (hv:v∈V) (hu:σ.mulVec v∈V):
    actualFixedSeries (bipyramidVertices V v (σ.mulVec v)) height.castSucc (extendMatrix σ) 1=
      actualFixedSeries V height σ 1:=by
  ext k
  simp only [actualFixedSeries,PowerSeries.coeff_mk]
  exact_mod_cast (Nat.card_congr (Equiv.ofBijective _ (bipyramidFixedEmbed_bij V v height σ hv hu (1*k)))).symm

end
end ClarkeDilates
