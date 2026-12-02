module
public import AUEdgeRep
public import Mathlib.FieldTheory.Finite.Extension
@[expose] public section
namespace PureMulti
open Matrix Module Submodule Set Classical
noncomputable section
universe u v
variable {F:Type u} {K:Type v} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] {n m:ℕ}

omit [Algebra F K] [FiniteDimensional F K] in
theorem au_orth_base_iff (f:F→+*K) (U:Submodule F (Fin n→F)) (x:Fin n→K) :
    x∈auDotOrth (auBaseSpan f U) ↔ ∀ u∈U, (f∘u)⬝ᵥx=0 := by
  rw [mem_auDotOrth]
  constructor
  · intro h u hu
    exact h _ (subset_span ⟨u,hu,rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u,hu,rfl⟩:=hw
      exact h u hu
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
    | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]

def auFlatVector (e:K≃ₗ[F](Fin m→F)) : (Fin n→K)≃ₗ[F] Matrix (Fin n) (Fin m) F :=
  LinearEquiv.piCongrRight (fun _=>e)

def auFlatCode (e:K≃ₗ[F](Fin m→F)) (C:Submodule K (Fin n→K)) : Submodule F (Matrix (Fin n) (Fin m) F) :=
  (C.restrictScalars F).map (auFlatVector e).toLinearMap

omit [FiniteDimensional F K] in
theorem au_flat_orth_iff (e:K≃ₗ[F](Fin m→F)) (U:Submodule F (Fin n→F)) (x:Fin n→K) :
    auFlatVector e x∈orthCode U ↔ x∈auDotOrth (auBaseSpan (algebraMap F K) U) := by
  rw [au_orth_base_iff]
  change (∀u∈U,∀b:Fin m,∑i:Fin n,u i*e (x i) b=0) ↔ _
  have he (u:Fin n→F) : e ((algebraMap F K ∘ u)⬝ᵥx)=fun b=>∑ i:Fin n,u i*e (x i) b := by
    have hh : (algebraMap F K ∘ u)⬝ᵥx=∑ i:Fin n,u i • x i := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      exact (Algebra.smul_def (u i) (x i)).symm
    rw [hh,map_sum]
    simp only [map_smul]
    funext b
    simp
  constructor
  · intro h u hu
    apply e.injective
    rw [he,map_zero]
    exact funext (h u hu)
  · intro h u hu b
    have hb := congrFun (he u) b
    rw [h u hu,map_zero] at hb
    exact hb.symm

omit [FiniteDimensional F K] in
theorem au_flat_rank (e:K≃ₗ[F](Fin m→F)) (hm:finrank F K=m)
    (C:Submodule K (Fin n→K)) (U:Submodule F (Fin n→F)) :
    matrixCodeRank (auFlatCode e C) U=m*auVectorRank (algebraMap F K) C U := by
  let H:=(auFlatVector (n:=n) e)
  let D:=auDotOrth (auBaseSpan (algebraMap F K) U)
  have he : auFlatCode e C⊓orthCode U = ((C⊓D).restrictScalars F).map H.toLinearMap := by
    ext M
    constructor
    · rintro ⟨hM,hO⟩
      obtain ⟨x,hx,rfl⟩:=hM
      exact ⟨x,⟨hx,(au_flat_orth_iff e U x).mp hO⟩,rfl⟩
    · rintro ⟨x,⟨hx,hD⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(au_flat_orth_iff e U x).mpr hD⟩
  unfold matrixCodeRank auVectorRank
  rw [he]
  change finrank F ((C.restrictScalars F).map H.toLinearMap) -
    finrank F (((C⊓D).restrictScalars F).map H.toLinearMap) = m*(finrank K C-finrank K ↥(C⊓D))
  rw [LinearEquiv.finrank_map_eq H,LinearEquiv.finrank_map_eq H]
  change finrank F C-finrank F ↥(C⊓D)=_
  rw [←Module.finrank_mul_finrank F K C,←Module.finrank_mul_finrank F K ↥(C⊓D),hm,Nat.mul_sub]

/-- Every finite field has an extension of any positive prescribed degree. -/
theorem au_exact_extension (F:Type u) [Field F] [Finite F] (m:ℕ) (hm:0<m) :
    ∃ (L:Type) (hL:Field L), letI : Field L:=hL
    ∃ (_hA:Algebra F L) (_hD:FiniteDimensional F L), finrank F L=m := by
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let : NeZero m := ⟨ne_of_gt hm⟩
  let L := FiniteField.Extension F (ringChar F) m
  exact ⟨L,inferInstance,inferInstance,inferInstance,FiniteField.finrank_extension F (ringChar F) m⟩

/-- Actual matrix-code existence, width n−1, for either boundary rank. -/
theorem au_boundary_matrix_code {F:Type u} [Field F] [Finite F] {n k:ℕ} (hn:2≤n)
    (X:Submodule F (Fin n→F)) (hX:finrank F X=k) (hk:k=1∨k=n-1) :
    ∃ C:Submodule F (Matrix (Fin n) (Fin (n-1)) F),
      ∀U:Submodule F (Fin n→F), matrixCodeRank C U=(n-1)*auRank X k U := by
  obtain ⟨L,hL,hA,hD,hdeg⟩:= au_exact_extension F (n-1) (by omega)
  let : Field L:=hL
  let : Algebra F L:=hA
  let : FiniteDimensional F L:=hD
  let b : Basis (Fin (n-1)) F L := (Module.finBasis F L).reindex (finCongr hdeg)
  let e:L≃ₗ[F](Fin (n-1)→F):=b.equivFun
  obtain ⟨C,hrep⟩ : ∃C:Submodule L (Fin n→L),∀U:Submodule F (Fin n→F),
      auVectorRank (algebraMap F L) C U=auRank X k U := by
    rcases hk with hk|hk
    · obtain ⟨C,_,h⟩:=rank_one_vector_code (K:=L) hn hdeg X (hX.trans hk)
      refine ⟨C,fun U=>?_⟩
      rw [hk]
      exact h U
    · obtain ⟨C,_,h⟩:=rank_corank_one_vector_code (K:=L) hn hdeg X (hX.trans hk)
      refine ⟨C,fun U=>?_⟩
      rw [hk]
      exact h U
  exact ⟨auFlatCode e C,fun U=>by rw [au_flat_rank e hdeg C U,hrep]⟩

#print axioms au_boundary_matrix_code
end
end PureMulti
