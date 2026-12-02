module
public import AdaptedBasis
public import BlockRank
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u} {V W:Type*}[Field F][Field K]
variable [AddCommGroup V][Module F V][AddCommGroup W][Module K W]

theorem semilinear_span_image (f:F→+*K)(L:V→ₛₗ[f]W)(S:Set V):
    span K (L '' (span F S:Set V))=span K (L '' S) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact subset_span ⟨x,hx,rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smulₛₗ]; exact smul_mem _ _ hx
  · exact span_mono (image_mono subset_span)

variable {E1 E2:Type*}[Fintype E1][DecidableEq E1][Fintype E2][DecidableEq E2]

def embeddedLinear (f:F→+*K) : (E1→F)→ₛₗ[f](E1→K) where
  toFun := embedded f
  map_add' x y:=by ext i; simp [embedded]
  map_smul' c x:=by
    ext i
    change f (c*x i)=f c*f (x i)
    exact map_mul f _ _

def matrixLinear {r:ℕ}(a:E1→Fin r→K) : (E1→K)→ₗ[K](Fin r→K) :=
  (Matrix.of fun j i=>a i j).mulVecLin

theorem matrixLinear_apply {r:ℕ}(a:E1→Fin r→K)(x:E1→K):
    matrixLinear a x=matrixImage a x:=rfl

def factorSemilinear {r:ℕ}(f:F→+*K)(a:E1→Fin r→K):
    (E1→F)→ₛₗ[f](Fin r→K) := (matrixLinear a).comp (embeddedLinear f)

theorem factorSemilinear_apply {r:ℕ}(f:F→+*K)(a:E1→Fin r→K)(x:E1→F):
    factorSemilinear f a x=FulcherCoordinate.representedVector f a x:=rfl

def blockSemilinear {r1 r2:ℕ}(f:F→+*K)(a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K):
    (E1→F)×(E2→F)→ₛₗ[f](Fin r1→K)×(Fin r2→K) where
  toFun := blockImage f a b T
  map_add' x y := by
    change (factorSemilinear f a (x.1+y.1)+factorSemilinear f T (x.2+y.2),
      factorSemilinear f b (x.2+y.2))=_
    change _=(factorSemilinear f a x.1+factorSemilinear f T x.2+
      (factorSemilinear f a y.1+factorSemilinear f T y.2),
      factorSemilinear f b x.2+factorSemilinear f b y.2)
    simp only [map_add]
    rw [add_add_add_comm]
  map_smul' c x:=by
    change (factorSemilinear f a (c•x.1)+factorSemilinear f T (c•x.2),
      factorSemilinear f b (c•x.2))=_
    change _=(f c • (factorSemilinear f a x.1+factorSemilinear f T x.2),
      f c • factorSemilinear f b x.2)
    simp only [map_smulₛₗ,smul_add]

theorem factor_rank_basis {r:ℕ}{I:Type*}[Fintype I](f:F→+*K)(a:E1→Fin r→K)
    (S:Submodule F (E1→F))(v:I→E1→F)(hv:span F (range v)=S):
    representedRank f a S=finrank K (LinearMap.range
      (Fintype.linearCombination K (fun i=>factorSemilinear f a (v i)))) := by
  change finrank K (span K (factorSemilinear f a '' (S:Set (E1→F))))=_
  rw [Fintype.range_linearCombination]
  change _=finrank K (span K (range ((factorSemilinear f a) ∘ v)))
  rw [Set.range_comp]
  rw [←hv,semilinear_span_image]

variable (U:Submodule F ((E1→F)×(E2→F))) {r1 r2:ℕ}
variable (f:F→+*K)(a:E1→Fin r1→K)(b:E2→Fin r2→K)

def leftLinear : (Fin (finrank F (firstSlice U))→K)→ₗ[K](Fin r1→K) :=
  Fintype.linearCombination K (fun j=>factorSemilinear f a (leftBasis U j))

def offsetLinear : (Fin (finrank F (secondProjection U))→K)→ₗ[K](Fin r1→K) :=
  Fintype.linearCombination K (fun j=>factorSemilinear f a (liftBasis U j).1)

def rightLinear : (Fin (finrank F (secondProjection U))→K)→ₗ[K](Fin r2→K) :=
  Fintype.linearCombination K (fun j=>factorSemilinear f b (projBasis U j))

def coordLinear : (Fin (finrank F (secondProjection U))→K)→ₗ[K](E2→K) :=
  Fintype.linearCombination K (fun j=>embedded f (projBasis U j))

theorem left_rank : finrank K (leftLinear U f a).range=representedRank f a (firstSlice U) :=
  (factor_rank_basis f a _ _ (leftBasis_span U)).symm

theorem right_rank : finrank K (rightLinear U f b).range=representedRank f b (secondProjection U) :=
  (factor_rank_basis f b _ _ (projBasis_span U)).symm

theorem coordLinear_injective : Function.Injective (coordLinear U f) := by
  have hli:LinearIndependent K (fun j=>embedded f (projBasis U j)) :=
    (RecskiRank.map_independent_iff f (projBasis U)).mpr (projBasis_li U)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply funext
  intro j
  apply (Fintype.linearIndependent_iff.mp hli) x _ j
  simpa [coordLinear,Fintype.linearCombination_apply] using hx

#print axioms semilinear_span_image
#print axioms coordLinear_injective
end
end QFreeProduct
