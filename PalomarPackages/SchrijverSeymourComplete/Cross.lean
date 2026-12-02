module
public import DetModel
public import Projection
public import ScalarClip
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- Wedge with the chosen pivot, recorded by the pairs (0,j+1). It is bilinear. -/
def cross (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V) :
    V →ₗ[K] (I → Fin n → K) where
  toFun v i j := F i w 0 * F i v j.succ - F i v 0 * F i w j.succ
  map_add' a b := by ext i j; simp; ring
  map_smul' c a := by ext i j; simp [smul_eq_mul]; ring

@[simp] theorem cross_apply (F : I → V →ₗ[K] (Fin (n+1) → K))
    (w v : V) (i : I) (j : Fin n) :
    cross F w v i j = F i w 0 * F i v j.succ - F i v 0 * F i w j.succ := rfl

theorem cross_pencil (F : I → V →ₗ[K] (Fin (n+1) → K))
    (w v : V) (t : K) : cross F (w+t • v) = cross F w + t • cross F v := by
  ext x i j
  simp [smul_eq_mul]
  ring

def projected (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V) :
    I → V →ₗ[K] (Fin n → K) := fun i => (projAlong (F i w)).comp (F i)

theorem projected_surjective (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V)
    (hs : ∀ i, Function.Surjective (F i)) (i : I) :
    Function.Surjective (projected F w i) :=
  (projAlong_surjective _).comp (hs i)

theorem cross_proj (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V)
    (hw : ∀ i, F i w 0 ≠ 0) (v : V) (i : I) (j : Fin n) :
    cross F w v i j = F i w 0 * projected F w i v j := by
  simp [projected]
  field_simp [hw i]

theorem cross_ker_eq (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V)
    (hw : ∀ i, F i w 0 ≠ 0) :
    LinearMap.ker (cross F w) = LinearMap.ker (LinearMap.pi (projected F w)) := by
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    ext i j
    have he := congrFun (congrFun hv i) j
    rw [cross_proj F w hw] at he
    exact (mul_eq_zero.mp he).resolve_left (hw i)
  · intro hv
    ext i j
    rw [cross_proj F w hw]
    have he := congrFun (congrFun hv i) j
    change projected F w i v j = 0 at he
    rw [he,mul_zero]
    rfl

/-- Coordinatewise nonzero dilation. -/
def diagScale (a : I → K) (ha : ∀ i, a i ≠ 0) : (I→K) ≃ₗ[K] (I→K) where
  toFun v i := a i*v i
  invFun v i := (a i)⁻¹ * v i
  left_inv v := by ext i; simp [ha i]
  right_inv v := by ext i; simp [ha i]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [smul_eq_mul]; ring

@[simp] theorem diagScale_apply (a : I → K) (ha : ∀ i, a i ≠ 0) (v : I→K) (i:I) :
    diagScale a ha v i = a i*v i := rfl

theorem contraction_eq_map (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V)
    (hw : ∀ i, F i w 0 ≠ 0) :
    detContraction F w =
      (detSpan (projected F w)).map (diagScale (fun i => F i w 0) hw).toLinearMap := by
  unfold detContraction detSpan
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨detVec (projected F w) v,mem_range_self v,?_⟩
    ext i
    have hrow : (fun j => F i ((Fin.cons w v : Fin (n+1) → V) j)) = Fin.cons (F i w) (fun j => F i (v j)) := by
      funext j; exact Fin.cases rfl (fun j => rfl) j
    change F i w 0 * (Matrix.of (fun j => projAlong (F i w) (F i (v j)))).det =
      (Matrix.of (fun j => F i ((Fin.cons w v : Fin (n+1) → V) j))).det
    rw [hrow]
    exact (projAlong_det (F i w) (hw i) (fun j => F i (v j))).symm
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    refine ⟨v,?_⟩
    ext i
    have hrow : (fun j => F i ((Fin.cons w v : Fin (n+1) → V) j)) = Fin.cons (F i w) (fun j => F i (v j)) := by
      funext j; exact Fin.cases rfl (fun j => rfl) j
    change (Matrix.of (fun j => F i ((Fin.cons w v : Fin (n+1) → V) j))).det =
      F i w 0 * (Matrix.of (fun j => projAlong (F i w) (F i (v j)))).det
    rw [hrow]
    exact projAlong_det (F i w) (hw i) (fun j => F i (v j))

variable [Fintype I] [DecidableEq I]

theorem projected_noClip (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V)
    (hw : ∀ i, F i w 0 ≠ 0) (hD : NoClip (detContraction F w)) :
    NoClip (detSpan (projected F w)) := by
  intro A ha hb
  obtain ⟨y,hy,hout⟩ := hD A ha hb
  rw [contraction_eq_map F w hw] at hy hout
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨x,hx,?_⟩
  intro h
  apply hout
  refine ⟨clip A x,h,?_⟩
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

omit [DecidableEq I] in
theorem projected_dim_le (F : I → V →ₗ[K] (Fin (n+1) → K)) (w : V)
    (hw : ∀ i, F i w 0 ≠ 0) :
    Module.finrank K (detSpan (projected F w)) ≤ Module.finrank K (detSpan F) := by
  have he := (diagScale (fun i => F i w 0) hw).finrank_map_eq (detSpan (projected F w))
  rw [← contraction_eq_map F w hw] at he
  rw [← he]
  exact Submodule.finrank_mono (contraction_le F w)

end DeterminantalKneser
