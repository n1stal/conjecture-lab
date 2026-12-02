module
public import QHitModel
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
@[expose] public section
namespace QHit
open scoped BigOperators
noncomputable section
open Classical
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def line (v:V) : Submodule K V := Submodule.span K {v}
def quotMap (v:V) : V →ₗ[K] V ⧸ line (K:=K) v := (line v).mkQ
@[instance_reducible] noncomputable def quotientFintype (v:V) : Fintype (V ⧸ line (K:=K) v) :=
  Fintype.ofFinite _
def imageRows {m:ℕ} (U:Fin m→Submodule K V) (v:V) :=
  fun i => (U i).map (quotMap v)
def quotRows {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U) :
    Rows (imageRows U v) :=
  fun i => ⟨quotMap v (a i:V), Submodule.mem_map.mpr ⟨a i,(a i).property,rfl⟩⟩

omit [Fintype K] [Fintype V] in
theorem spanRows_quot {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U) :
    spanRows (quotRows U v a) = (spanRows a).map (quotMap v) := by
  simp only [spanRows, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨a i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨y,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

omit [Fintype K] in
theorem finrank_quot (v:V) (hv:v≠0) :
    Module.finrank K (V ⧸ line (K:=K) v) = Module.finrank K V-1 := by
  have h := (line (K:=K) v).finrank_quotient_add_finrank
  have h1 : Module.finrank K (line (K:=K) v)=1 := finrank_span_singleton hv
  rw [h1] at h
  omega

omit [Fintype K] in
theorem map_rank_inf (S:Submodule K V) (v:V) :
    Module.finrank K (S.map (quotMap v)) + Module.finrank K ((S ⊓ line v) : Submodule K V) =
      Module.finrank K S := by
  let f := (quotMap (K:=K) v).domRestrict S
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [show LinearMap.range f = S.map (quotMap v) from LinearMap.range_domRestrict S _,
      ← Submodule.finrank_map_subtype_eq S (LinearMap.ker f)] at h
  have hk : LinearMap.ker f = (line (K:=K) v).comap S.subtype := by
    rw [show f = (quotMap (K:=K) v).domRestrict S from rfl, LinearMap.ker_domRestrict, quotMap, Submodule.ker_mkQ]
  rw [hk, Submodule.map_comap_subtype] at h
  exact h

omit [Fintype K] in
theorem rowRank_quot_mem {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U)
    (hv:v≠0) (hm:v∈spanRows a) :
    rowRank (quotRows U v a) + 1 = rowRank a := by
  rw [rowRank, spanRows_quot]
  have h := map_rank_inf (spanRows a) v
  have hle : line (K:=K) v ≤ spanRows a := (Submodule.span_singleton_le_iff_mem v (spanRows a)).mpr hm
  have h1 : Module.finrank K (line (K:=K) v)=1 := finrank_span_singleton hv
  rw [inf_eq_right.mpr hle, h1] at h
  exact h

omit [Fintype K] in
theorem rowRank_quot_notMem {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U)
    (hm:v∉spanRows a) :
    rowRank (quotRows U v a) = rowRank a := by
  rw [rowRank, spanRows_quot]
  have h := map_rank_inf (spanRows a) v
  rw [show spanRows a ⊓ line (K:=K) v=⊥ from
      (Submodule.disjoint_span_singleton_of_notMem hm).eq_bot] at h
  simpa [rowRank] using h

omit [Fintype K] in
theorem rowRank_quot {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U)
    (hv:v≠0) :
    rowRank (quotRows U v a) = if v∈spanRows a then rowRank a-1 else rowRank a := by
  classical
  split_ifs with hm
  · have := rowRank_quot_mem U v a hv hm
    omega
  · exact rowRank_quot_notMem U v a hm

omit [Fintype K] [Fintype V] in
theorem rowRank_le_m {m:ℕ} (U:Fin m→Submodule K V) (a:Rows U) :
    rowRank a ≤ m := by
  change Module.finrank K (Submodule.span K (Set.range fun i:Fin m => (a i:V))) ≤ m
  exact (finrank_range_le_card (R:=K) (fun i:Fin m => (a i:V))).trans_eq (Fintype.card_fin m)

omit [Fintype K] in
theorem rowRank_le_finrank {m:ℕ} (U:Fin m→Submodule K V) (a:Rows U) :
    rowRank a ≤ Module.finrank K V :=
  Submodule.finrank_le _

omit [Fintype K] in
theorem rowRank_add_head {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U) :
    Module.finrank K (Submodule.span K (insert v (Set.range fun i => (a i:V)))) =
      if v∈spanRows a then rowRank a else rowRank a+1 := by
  classical
  rw [Submodule.span_insert, sup_comm]
  change Module.finrank K ((spanRows a) ⊔ line (K:=K) v : Submodule K V) = _
  split_ifs with hm
  · have hl : line (K:=K) v ≤ spanRows a := (Submodule.span_singleton_le_iff_mem v (spanRows a)).mpr hm
    rw [sup_eq_left.mpr hl]
    rfl
  · exact Submodule.finrank_sup_span_singleton hm

omit [Fintype K] in
theorem rowRank_add_head_quot {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U)
    (hv:v≠0) :
    Module.finrank K (Submodule.span K (insert v (Set.range fun i => (a i:V)))) =
      rowRank (quotRows U v a)+1 := by
  classical
  rw [rowRank_add_head, rowRank_quot U v a hv]
  split_ifs with hm
  · have := rowRank_quot_mem U v a hv hm
    omega
  · rfl

end
end QHit
