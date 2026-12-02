module
public import QHitMain
public import QHitLineGroup
public import QHitSourceWeight
@[expose] public section
namespace QHit
open Finset Polynomial Classical
open scoped BigOperators
noncomputable section
variable {K V:Type*} [hK:Field K] [hFK:Fintype K] [hV:AddCommGroup V] [hM:Module K V] [hFV:Fintype V]

def lineImageRows {m:ℕ} (U:Fin m→Submodule K V) (L:Submodule K V) :
    Fin m→Submodule K (V⧸L) := fun i => (U i).map L.mkQ

def lineQuotRows {m:ℕ} (U:Fin m→Submodule K V) (L:Submodule K V) (a:Rows U) :
    Rows (lineImageRows U L) := fun i => ⟨L.mkQ (a i:V),Submodule.mem_map.mpr ⟨a i,(a i).property,rfl⟩⟩

def lineQuotientPoly {m:ℕ} (U:Fin m→Submodule K V) (L:Submodule K V) : ℚ[X] :=
  ∑ a:Rows U,
    (weight (Fintype.card K) (Module.finrank K V-1) (rowRank (lineQuotRows U L a))).comp
      (C ((Fintype.card K:ℚ)⁻¹)*X)

theorem lineQuotientPoly_eq {m:ℕ} (U:Fin m→Submodule K V) (v:V) :
    quotientPoly U v=lineQuotientPoly U (line (K:=K) v) := rfl

theorem rowPoly_line_step {m:ℕ} (U:Fin (m+1)→Submodule K V) (hm:m<Module.finrank K V) :
    C ((Fintype.card K:ℚ)^(Module.finrank K V)-1)*rowPoly U =
      (Fintype.card K-1) • ∑ L:ProjectiveLine K V,
        if L.val≤U 0 then X*lineQuotientPoly (tail U) L.val else lineQuotientPoly (tail U) L.val := by
  rw [rowPoly_step U hm,←sum_line_nonzero (K:=K) (V:=V) (fun L=>if L≤U 0 then X*lineQuotientPoly (tail U) L else lineQuotientPoly (tail U) L)]
  apply sum_congr rfl
  intro v _
  rw [lineQuotientPoly_eq]
  by_cases hv:v=0
  · simp [hv]
  · simp only [hv,ite_false,line,Submodule.span_singleton_le_iff_mem]

theorem quotientPoly_comp_eq {m:ℕ} (U:Fin m→Submodule K V) (v:V) (hv:v≠0) :
    letI := quotientFintype (K:=K) v
    quotientPoly U v = C (quotFiberCount U v:ℚ)*
      (rowPoly (imageRows U v)).comp (C ((Fintype.card K:ℚ)⁻¹)*X) := by
  let := quotientFintype (K:=K) v
  unfold quotientPoly
  rw [sum_rows_quot U v (fun b =>
    (weight (Fintype.card K) (Module.finrank K V-1) (rowRank b)).comp
      (C ((Fintype.card K:ℚ)⁻¹)*X))]
  rw [←finrank_quot v hv, nsmul_eq_mul]
  unfold rowPoly
  have hs := map_sum (compRingHom (C ((Fintype.card K:ℚ)⁻¹)*X))
    (fun b:Rows (imageRows U v)=>weight (Fintype.card K) (Module.finrank K (V⧸line (K:=K) v)) (rowRank b)) univ
  change (∑ b:Rows (imageRows U v),weight _ _ (rowRank b)).comp _ =
    ∑ b:Rows (imageRows U v),(weight _ _ (rowRank b)).comp (C ((Fintype.card K:ℚ)⁻¹)*X) at hs
  rw [←hs]
  simp

omit [Fintype K] in
theorem line_nonzero_rep (L:Submodule K V) (hL:Module.finrank K L=1) :
    ∃v:V,v≠0 ∧ line (K:=K) v=L := by
  by_contra! h
  have hb : L=⊥ := by
    rewrite [eq_bot_iff]
    intro v hv
    by_contra hv0
    have hline:line (K:=K) v≤L := (Submodule.span_singleton_le_iff_mem v L).mpr hv
    have hne:line (K:=K) v≠L := h v (by simpa using hv0)
    apply hne
    apply Submodule.eq_of_le_of_finrank_eq hline
    rw [line,finrank_span_singleton (by simpa using hv0),hL]
  rw [hb,finrank_bot] at hL
  omega

def containedCount {m:ℕ} (U:Fin m→Submodule K V) (L:Submodule K V) : ℕ :=
  (univ.filter fun i=> L≤U i).card

@[instance_reducible] noncomputable def lineQuotFintype (L:Submodule K V) : Fintype (V⧸L) := Fintype.ofFinite _

theorem lineQuotientPoly_comp_eq {m:ℕ} (U:Fin m→Submodule K V)
    (L:Submodule K V) (hL:Module.finrank K L=1) :
    letI := lineQuotFintype L
    lineQuotientPoly U L = C ((Fintype.card K:ℚ)^(containedCount U L))*
      (rowPoly (lineImageRows U L)).comp (C ((Fintype.card K:ℚ)⁻¹)*X) := by
  obtain ⟨v,hv,hvL⟩ := line_nonzero_rep L hL
  subst L
  rw [←lineQuotientPoly_eq,quotientPoly_comp_eq U v hv,quotFiberCount_pow U v hv]
  push_cast
  unfold containedCount line
  simp only [Submodule.span_singleton_le_iff_mem]
  rfl

#print axioms rowPoly_line_step
#print axioms lineQuotientPoly_comp_eq
end
end QHit
