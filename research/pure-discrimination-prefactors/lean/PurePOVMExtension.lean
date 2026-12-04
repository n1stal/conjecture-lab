module
public import PurePhysical
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Finset Matrix
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {d k n m:ℕ}

def hilbertBasis (d:ℕ)(i:Fin d):Hilbert d:=EuclideanSpace.basisFun (Fin d) ℂ i

def columns (L:Hilbert d→ₗ[ℂ]Hilbert k):Matrix (Fin k) (Fin d) ℂ:=
  fun i j=>L (hilbertBasis d j) i

lemma basis_expansion (u:Hilbert d):(∑i:Fin d,u i•hilbertBasis d i)=u:=by
  have h:=(EuclideanSpace.basisFun (Fin d) ℂ).sum_repr u
  simpa [hilbertBasis] using h

lemma columns_action (L:Hilbert d→ₗ[ℂ]Hilbert k)(u:Hilbert d):
    WithLp.toLp 2 (columns L*ᵥ⇑u)=L u := by
  have h:=congrArg L (basis_expansion u)
  simp only [map_sum,map_smul] at h
  apply PiLp.ext
  intro i
  let E:Hilbert k→ₗ[ℂ]ℂ:=PiLp.projₗ (𝕜:=ℂ) 2 (fun _:Fin k=>ℂ) i
  have hi:=congrArg E h
  simp only [map_sum,map_smul] at hi
  change (∑j:Fin d,columns L i j*u j)=(L u) i
  simpa [columns,E,PiLp.projₗ,smul_eq_mul,mul_comm] using hi

lemma columns_gram (L:Hilbert d→ₗ[ℂ]Hilbert k)(i j:Fin d):
    ((columns L)ᴴ*columns L) i j=⟪L (hilbertBasis d i),L (hilbertBasis d j)⟫_ℂ := by
  simp only [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply sum_congr rfl
  intro a _
  exact mul_comm _ _

lemma columns_born (L:Hilbert d→ₗ[ℂ]Hilbert k)(u:Hilbert d):
    ((star (⇑u)) ⬝ᵥ (((columns L)ᴴ*columns L)*ᵥ⇑u)).re=‖L u‖^2 := by
  have h:=inner_mulVec_gram (columns L) u u
  rw [columns_action] at h
  rw [←h]
  have he:⟪L u,L u⟫_ℂ=((‖L u‖^2:ℝ):ℂ):=by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [he,Complex.ofReal_re]

def splitRegister (y:Fin n):EuclideanSpace ℂ (Fin n×Fin k)→ₗ[ℂ]Hilbert k where
  toFun u:=WithLp.toLp 2 (fun q=>u (y,q))
  map_add' u v:=by
    apply PiLp.ext
    intro i
    rfl
  map_smul' a u:=by
    apply PiLp.ext
    intro i
    rfl

lemma register_gram (u v:EuclideanSpace ℂ (Fin n×Fin k)):
    (∑y:Fin n,⟪splitRegister y u,splitRegister y v⟫_ℂ)=⟪u,v⟫_ℂ := by
  simp [splitRegister,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]

lemma split_flatten {Γ:Gram m}{p:Prior m}(M:WeightedStep Γ p)(y:Fin M.outcomes)(i:Fin m):
    splitRegister y (flattenStep M i)=M.vec y i := by
  apply PiLp.ext
  intro q
  rfl

/-- Orthogonal completion of a physical span isometry. The residual
operator is supported only on the orthogonal complement of the
possible input states. -/
lemma projection_gram (S:Submodule ℂ (Hilbert d))(u v:Hilbert d):
    ⟪S.orthogonalProjectionOnto u,S.orthogonalProjectionOnto v⟫_ℂ+
      ⟪u-S.starProjection u,v-S.starProjection v⟫_ℂ=⟪u,v⟫_ℂ := by
  have ha:⟪u-S.starProjection u,S.starProjection v⟫_ℂ=0:=
    S.starProjection_inner_eq_zero u _ (S.starProjection_apply_mem v)
  have hb:⟪S.starProjection u,v-S.starProjection v⟫_ℂ=0:=by
    rw [←inner_conj_symm, S.starProjection_inner_eq_zero v _ (S.starProjection_apply_mem u)]
    simp
  change ⟪S.starProjection u,S.starProjection v⟫_ℂ+
    ⟪u-S.starProjection u,v-S.starProjection v⟫_ℂ=_
  calc
    _=⟪S.starProjection u+(u-S.starProjection u),
      S.starProjection v+(v-S.starProjection v)⟫_ℂ:=by
        simp only [inner_add_left,inner_add_right,ha,hb,add_zero,zero_add]
    _=_:=by abel_nf

/-- Every weighted Gram measurement is literally an ordinary PSD
complete POVM on the full original Hilbert space, adding at most one
zero-probability outcome. No restriction of the original state space
or assumption of an arbitrary posterior map is needed. -/
theorem weightedStep_full_POVM (ψ:Fin m→Hilbert d)(p:Prior m)
    (M:WeightedStep (actualGram ψ) p):
    ∃ E:PhysicalPOVM d (M.outcomes+1),
      (∀y:Fin M.outcomes,∀i:Fin m,actualWeightedBorn E ψ p y.castSucc i=posterior M y i) ∧
      (∀i:Fin m,actualWeightedBorn E ψ p (Fin.last M.outcomes) i=0) := by
  classical
  let S:=LinearMap.range (combination (scaledSignal ψ p))
  obtain ⟨V,hV⟩:=weightedStep_physical ψ p M
  let L:Fin M.outcomes→Hilbert d→ₗ[ℂ]Hilbert M.dimension:=
    fun y=>(splitRegister y).comp (V.toLinearMap.comp S.orthogonalProjectionOnto.toLinearMap)
  let J:Hilbert d→ₗ[ℂ]Hilbert d:=LinearMap.id-S.starProjection.toLinearMap
  let effect:Fin (M.outcomes+1)→Matrix (Fin d) (Fin d) ℂ:=
    Fin.lastCases ((columns J)ᴴ*columns J) (fun y=>(columns (L y))ᴴ*columns (L y))
  have hL(y:Fin M.outcomes)(u:Hilbert d):L y u=splitRegister y (V (S.orthogonalProjectionOnto u)):=rfl
  have hJ(u:Hilbert d):J u=u-S.starProjection u:=rfl
  have hpos(y:Fin (M.outcomes+1)):(effect y).PosSemidef:=by
    refine Fin.lastCases ?_ (fun q=>?_) y
    · simp only [effect,Fin.lastCases_last]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · simp only [effect,Fin.lastCases_castSucc]
      exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsum:(∑y,effect y)=1:=by
    ext i j
    rw [Fin.sum_univ_castSucc,Matrix.add_apply,Matrix.sum_apply]
    simp only [effect,Fin.lastCases_castSucc,Fin.lastCases_last,columns_gram]
    simp_rw [hL,hJ]
    rw [register_gram,V.inner_map_map,projection_gram]
    rw [hilbertBasis,EuclideanSpace.basisFun_inner,hilbertBasis,EuclideanSpace.basisFun_apply]
    simp [Matrix.one_apply,PiLp.single_apply,eq_comm]
  let E:PhysicalPOVM d (M.outcomes+1):=⟨effect,hpos,hsum⟩
  refine ⟨E,?_,?_⟩
  have hp(i:Fin m):S.orthogonalProjectionOnto (scaledSignal ψ p i)=rangeMember (scaledSignal ψ p) i:=
    S.orthogonalProjectionOnto_mem_subspace_eq_self (rangeMember (scaledSignal ψ p) i)
  intro y i
  unfold actualWeightedBorn
  change ((star (⇑(scaledSignal ψ p i))) ⬝ᵥ
      (effect y.castSucc*ᵥ⇑(scaledSignal ψ p i))).re=_
  simp only [effect,Fin.lastCases_castSucc,columns_born,hL,hp,hV,split_flatten]
  rfl
  intro i
  unfold actualWeightedBorn
  change ((star (⇑(scaledSignal ψ p i))) ⬝ᵥ
      (effect (Fin.last M.outcomes)*ᵥ⇑(scaledSignal ψ p i))).re=0
  simp only [effect,Fin.lastCases_last,columns_born,hJ]
  have hj:S.starProjection (scaledSignal ψ p i)=scaledSignal ψ p i:=
    S.starProjection_mem_subspace_eq_self (rangeMember (scaledSignal ψ p) i)
  rw [hj,sub_self,norm_zero]
  norm_num

#print axioms weightedStep_full_POVM
end PurePrefactor
end
