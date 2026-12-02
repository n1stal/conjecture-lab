module
public import QHitQuotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section
namespace QHit
open scoped BigOperators
noncomputable section
open Classical
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def rowsMap {m:ℕ} (U:Fin m→Submodule K V) (v:V) :
    Rows U →ₗ[K] Rows (imageRows U v) where
  toFun := quotRows U v
  map_add' a b := by
    funext i
    apply Subtype.ext
    exact map_add (quotMap v) (a i : V) (b i : V)
  map_smul' c a := by
    funext i
    apply Subtype.ext
    exact map_smul (quotMap v) c (a i : V)

omit [Fintype K] [Fintype V] in
theorem rowsMap_surjective {m:ℕ} (U:Fin m→Submodule K V) (v:V) :
    Function.Surjective (rowsMap U v) := by
  intro b
  have h (i:Fin m) := Submodule.mem_map.mp (b i).property
  choose x hx he using h
  refine ⟨fun i=>⟨x i,hx i⟩,?_⟩
  funext i
  exact Subtype.ext (he i)

omit [Fintype K] [Fintype V] in
theorem rowsMap_apply {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U) :
    rowsMap U v a = quotRows U v a := rfl

def rowsSection {m:ℕ} (U:Fin m→Submodule K V) (v:V) :
    Rows (imageRows U v) → Rows U := fun b =>
  Classical.choose (rowsMap_surjective U v b)

omit [Fintype K] [Fintype V] in
theorem rowsSection_spec {m:ℕ} (U:Fin m→Submodule K V) (v:V)
    (b:Rows (imageRows U v)) :
    rowsMap U v (rowsSection U v b) = b :=
  Classical.choose_spec (rowsMap_surjective U v b)

def rowsQuotEquiv {m:ℕ} (U:Fin m→Submodule K V) (v:V) :
    Rows U ≃ Rows (imageRows U v) × LinearMap.ker (rowsMap U v) where
  toFun a := ⟨rowsMap U v a,⟨a-rowsSection U v (rowsMap U v a), by
    rw [LinearMap.mem_ker, map_sub, rowsSection_spec, sub_self]⟩⟩
  invFun b := rowsSection U v b.1 + b.2
  left_inv a := by simp
  right_inv b := by
    have h : rowsMap U v (rowsSection U v b.1 + b.2) = b.1 := by
      rw [map_add, rowsSection_spec, LinearMap.mem_ker.mp b.2.property, add_zero]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change rowsSection U v b.1 + (b.2 : Rows U) -
        rowsSection U v (rowsMap U v (rowsSection U v b.1 + b.2)) = _
      rw [h]
      abel

def quotFiberCount {m:ℕ} (U:Fin m→Submodule K V) (v:V) : ℕ :=
  letI := Fintype.ofFinite (LinearMap.ker (rowsMap U v))
  Fintype.card (LinearMap.ker (rowsMap U v))

omit [Fintype K] in
theorem quotFiberCount_pos {m:ℕ} (U:Fin m→Submodule K V) (v:V) :
    0<quotFiberCount U v := by
  unfold quotFiberCount
  exact @Fintype.card_pos _ (Fintype.ofFinite _) inferInstance

omit [Fintype K] in
theorem sum_rows_quot {M:Type*} [AddCommMonoid M] {m:ℕ} (U:Fin m→Submodule K V)
    (v:V) (f:Rows (imageRows U v)→M) :
    letI := quotientFintype (K:=K) v
    (∑ a:Rows U, f (quotRows U v a)) =
      quotFiberCount U v • ∑ b:Rows (imageRows U v), f b := by
  let := quotientFintype (K:=K) v
  let := Fintype.ofFinite (LinearMap.ker (rowsMap U v))
  calc
    _ = ∑ p : Rows (imageRows U v) × LinearMap.ker (rowsMap U v), f p.1 := by
      apply Fintype.sum_equiv (rowsQuotEquiv U v)
      intro a
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ]
      rw [Finset.smul_sum]
      rfl

theorem card_submodule (S:Submodule K V) :
    Nat.card S = Fintype.card K ^ Module.finrank K S := by
  rw [Module.natCard_eq_pow_finrank (K:=K), Nat.card_eq_fintype_card]

theorem card_spanRows {m:ℕ} (U:Fin m→Submodule K V) (a:Rows U) :
    Nat.card (spanRows a) = Fintype.card K ^ rowRank a :=
  card_submodule _

theorem card_ambient : Fintype.card V = Fintype.card K ^ Module.finrank K V :=
  Module.card_eq_pow_finrank

end
end QHit
