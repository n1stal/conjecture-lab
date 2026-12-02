module
public import MatrixCodeModel
public import BlockGeneric
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {F K E B R J:Type*}[Field F][Field K][Algebra F K][FiniteDimensional F K]
variable [Fintype E][Fintype B][Fintype R][Fintype J]

def fieldGenerator (A:E→Matrix R B K):(R→K)→ₗ[K] Matrix E B K where
  toFun:=fun z e b=>∑i:R,A e i b*z i
  map_add':=by intro x y;ext e b; change ∑i:R,A e i b*(x i+y i)=(∑i:R,A e i b*x i)+(∑i:R,A e i b*y i);simp [mul_add,Finset.sum_add_distrib]
  map_smul':=by
    intro a x
    ext e b
    change ∑i:R,A e i b*(a*x i)=a*(∑i:R,A e i b*x i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring

def flatMat {m:ℕ}(h:(B→K)≃ₗ[F](Fin m→F))(P:Type*):Matrix P B K≃ₗ[F]Matrix P (Fin m) F:=
  LinearEquiv.piCongrRight (fun _=>h)

def uncurrMat (P Q:Type*) :Matrix P Q K≃ₗ[K]((P×Q)→K) where
  toFun:=fun M p=>M p.1 p.2
  invFun:=fun f i j=>f (i,j)
  left_inv:=by intro M;rfl
  right_inv:=by intro f;rfl
  map_add':=by intros;rfl
  map_smul':=by intros;rfl

def matrixCode {m:ℕ}(h:(B→K)≃ₗ[F](Fin m→F))(A:E→Matrix R B K):Submodule F (Matrix E (Fin m) F):=
  LinearMap.range ((flatMat h E).toLinearMap.comp ((fieldGenerator A).restrictScalars F))

theorem flat_restrict {m:ℕ}(h:(B→K)≃ₗ[F](Fin m→F))(Y:Matrix E J F)(M:Matrix E B K):
    codeRestriction Y (flatMat h E M)=flatMat h J (codeRestriction (Y.map (algebraMap F K)) M):=by
  ext j b
  change ∑e:E,Y e j*h (M e) b = h (fun c=>∑e:E,algebraMap F K (Y e j)*M e c) b
  have he:(fun c=>∑e:E,algebraMap F K (Y e j)*M e c)=(∑e:E,Y e j• M e):=by
    funext c
    simp [Algebra.smul_def]
  rw [he,map_sum]
  simp

theorem field_restrict_rank [DecidableEq B] (A:E→Matrix R B K)(Y:Matrix E J F):
    finrank K (LinearMap.range ((codeRestriction (Y.map (algebraMap F K))).comp (fieldGenerator A)))=
      (blockMatrix A (Y.map (algebraMap F K)) (fun _=>1)).rank := by
  let g: (R→K)→ₗ[K]Matrix J B K:=(codeRestriction (Y.map (algebraMap F K))).comp (fieldGenerator A)
  let Bm:=blockMatrix A (Y.map (algebraMap F K)) (fun _=>1)
  have hg:(uncurrMat (K:=K) J B).toLinearMap.comp g = Bm.transpose.mulVecLin:=by
    ext x ⟨j,b⟩
    change (∑e:E,algebraMap F K (Y e j)*(∑i:R,A e i b*x i))=
      ∑i:R,(∑e:E,A e i b*1*algebraMap F K (Y e j))*x i
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_one]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hRange:LinearMap.range (Bm.transpose.mulVecLin)=
      (LinearMap.range g).map (uncurrMat (K:=K) J B).toLinearMap:=by
    rw [←hg,LinearMap.range_comp]
  change finrank K (LinearMap.range g)=Bm.rank
  rw [←Matrix.rank_transpose Bm]
  change _=finrank K (LinearMap.range Bm.transpose.mulVecLin)
  rw [hRange]
  exact (LinearEquiv.finrank_eq ((uncurrMat (K:=K) J B).submoduleMap (LinearMap.range g)))

theorem matrixCode_rank_eq [DecidableEq B] {m:ℕ}
    (h:(B→K)≃ₗ[F](Fin m→F))(A:E→Matrix R B K)(Y:Matrix E J F)
    (U:Submodule F (E→F))(hY:LinearMap.range Y.mulVecLin=U):
    matrixCodeRank (matrixCode h A) U =
      finrank F K * (blockMatrix A (Y.map (algebraMap F K)) (fun _=>1)).rank := by
  let C:=matrixCode h A
  let g: (R→K)→ₗ[K]Matrix J B K:=(codeRestriction (Y.map (algebraMap F K))).comp (fieldGenerator A)
  let H:=flatMat h J
  have hr:LinearMap.range ((codeRestriction Y).comp C.subtype)=
      ((LinearMap.range g).restrictScalars F).map H.toLinearMap:=by
    ext M
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨z,hz⟩:=v.property
      refine ⟨g z,⟨z,rfl⟩,?_⟩
      change H (g z)=M
      rw [←hv]
      change _=codeRestriction Y v.val
      rw [←hz]
      exact (flat_restrict h Y (fieldGenerator A z)).symm
    · rintro ⟨N,⟨z,hz⟩,rfl⟩
      refine ⟨⟨flatMat h E (fieldGenerator A z),⟨z,rfl⟩⟩,?_⟩
      change codeRestriction Y (flatMat h E (fieldGenerator A z))=H N
      rw [←hz,flat_restrict]
      rfl
  change matrixCodeRank C U=_
  rw [matrixCodeRank_range C U Y hY,hr,
    ←LinearEquiv.finrank_eq (H.submoduleMap ((LinearMap.range g).restrictScalars F))]
  change finrank F (LinearMap.range g)=_
  rw [←Module.finrank_mul_finrank F K (LinearMap.range g)]
  congr 1
  exact field_restrict_rank A Y

#print axioms matrixCode_rank_eq
end
end PureMulti
