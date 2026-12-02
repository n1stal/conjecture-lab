module
public import GeometryPaths
@[expose] public section
namespace PlaneDeg
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

namespace Plane
variable (G : Plane P L) {inf : Option L} {M N : Matroid P}
variable {I J : Finset P} {x y z : P} {l : L}

noncomputable def clFin (N : Matroid P) (I : Finset P) : Finset P :=
  (Set.toFinite (N.closure (I : Set P))).toFinset

omit [DecidableEq P] in
@[simp] lemma mem_clFin : x∈clFin N I ↔ x∈N.closure (I : Set P) := by
  classical simp [clFin]
omit [DecidableEq P] in
@[simp] lemma coe_clFin : (clFin N I : Set P) = N.closure (I : Set P) := by
  ext x; exact mem_clFin
lemma clFin_ground (hN : N.E = (G.visible inf : Set P)) : clFin N I ⊆ G.visible inf := by
  intro x hx
  rw [mem_clFin] at hx
  change x∈(G.visible inf : Set P)
  rw [← hN]
  exact N.closure_subset_ground _ hx
omit [DecidableEq P] in
lemma clFin_contains (hI : (I : Set P) ⊆ N.E) : I ⊆ clFin N I := by
  intro x hx
  exact mem_clFin.mpr (N.mem_closure_of_mem hx hI)
omit [DecidableEq P] in
lemma clFin_mono (hIJ : I ⊆ J) : clFin N I ⊆ clFin N J := by
  intro x hx
  exact mem_clFin.mpr (N.closure_subset_closure (Finset.coe_subset.mpr hIJ) (mem_clFin.mp hx))
omit [DecidableEq P] in
lemma clFin_idem (N : Matroid P) (I : Finset P) : clFin N (clFin N I) = clFin N I := by
  ext x
  simp [N.closure_closure]
omit [DecidableEq P] in
lemma clFin_mono_closed (hIJ : I ⊆ clFin N J) : clFin N I ⊆ clFin N J := by
  simpa only [clFin_idem] using (clFin_mono (N:=N) hIJ)

omit [DecidableEq P] in
lemma indep_card_le_cl (hI : N.Indep (I : Set P)) (hIJ : I ⊆ clFin N J) : I.card ≤ J.card := by
  have h := N.eRk_mono (Finset.coe_subset.mpr hIJ)
  rw [coe_clFin, N.eRk_closure_eq, hI.eRk_eq_encard] at h
  have hh := h.trans (N.eRk_le_encard (J : Set P))
  simpa using hh
omit [DecidableEq P] in
lemma clFin_eq_of_indep_card (hI : N.Indep (I : Set P)) (hJ : N.Indep (J : Set P))
    (hc : I.card = J.card) (hJI : J ⊆ clFin N I) : clFin N J = clFin N I := by
  have hs : (J : Set P) ⊆ N.closure (I : Set P) := by simpa using Finset.coe_subset.mpr hJI
  have hr : N.eRk (N.closure (I : Set P)) ≤ N.eRk (J : Set P) := by
    rw [N.eRk_closure_eq,hI.eRk_eq_encard,hJ.eRk_eq_encard]
    simp [hc]
  have he := (N.isRkFinite_of_finite J.finite_toSet).closure_eq_closure_of_subset_of_eRk_ge_eRk hs hr
  apply Finset.coe_injective
  rw [coe_clFin,coe_clFin,he,N.closure_closure]

lemma orig_indep_size (hM : G.orig inf M) (hI : M.Indep (I : Set P)) : I.card ≤ 3 := by
  rcases ((hM.2 I).mp hI).2 with h|h <;> omega
lemma orig_ground_subset (hM : G.orig inf M) (hI : M.Indep (I : Set P)) : I ⊆ G.visible inf :=
  ((hM.2 I).mp hI).1
lemma orig_indep_small (hM:G.orig inf M) (hI:I⊆G.visible inf) (hc:I.card≤2) :
    M.Indep (I : Set P) := (hM.2 I).mpr ⟨hI,Or.inl hc⟩
omit [Fintype P] in
lemma card_pair (hxy:x≠y) : ({x,y}:Finset P).card=2 := by simp [hxy]
omit [Fintype P] in
lemma card_triple (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) : ({x,y,z}:Finset P).card=3 := by simp [hxy,hxz,hyz]
lemma triple_not_indep_of_line (hM:G.orig inf M) (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hxl:x∈G.slice inf l) (hyl:y∈G.slice inf l) (hzl:z∈G.slice inf l) :
    ¬ M.Indep ({x,y,z}:Set P) := by
  intro hi
  have h : M.Indep (({x,y,z}:Finset P):Set P) := by simpa using hi
  have hc := card_triple hxy hxz hyz
  rcases ((hM.2 _).mp h).2 with hh|hh
  · omega
  · exact hh.2 l (G.inactive_no_mem hxl) (by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption)

lemma line_in_cl (hM : G.orig inf M) (hNM:weakLE N M)
    (hN : N.E = (G.visible inf : Set P))
    (hxy:x≠y) (hind:N.Indep ({x,y}:Set P))
    (hx:x∈G.slice inf l) (hy:y∈G.slice inf l) : G.slice inf l ⊆ clFin N ({x,y}:Finset P) := by
  intro z hz
  have hzg : z∈N.E := hN.symm ▸ G.slice_sub hz
  by_cases hzp : z∈({x,y}:Finset P)
  · exact clFin_contains (by simpa using hind.subset_ground) hzp
  · have hznot : z∉({x,y}:Set P) := by simpa using hzp
    by_contra hzc
    have hi := (hind.insert_indep_iff_of_notMem hznot).mpr ⟨hzg,fun h => hzc (mem_clFin.mpr (by simpa using h))⟩
    have hzx : z≠x := fun h => hznot (by simp [h])
    have hzy : z≠y := fun h => hznot (by simp [h])
    exact G.triple_not_indep_of_line hM hzx hzy hxy hz hx hy (hNM _ hi)

omit [DecidableEq P] in
lemma pair_indep_of_outside (hx:N.Indep ({x}:Set P)) (hy:y∈N.E)
    (hyc:y∉clFin N ({x}:Finset P)) : N.Indep ({x,y}:Set P) := by
  have hxy : y≠x := fun h => hyc (clFin_contains (by simpa using hx.subset_ground) (by simp [h]))
  have h := (hx.insert_indep_iff_of_notMem (by simpa using hxy)).mpr
    (show y∈N.E \ N.closure ({x}:Set P) from ⟨hy,fun h => hyc (mem_clFin.mpr (by simpa using h))⟩)
  simpa [Set.pair_comm] using h
lemma triple_indep_of_outside (hxy:N.Indep ({x,y}:Set P)) (hz:z∈N.E)
    (hzc:z∉clFin N ({x,y}:Finset P)) : N.Indep ({x,y,z}:Set P) := by
  have hznot : z∉({x,y}:Set P) := fun he => hzc (clFin_contains (by simpa using hxy.subset_ground) (by simpa using he))
  have h := (hxy.insert_indep_iff_of_notMem hznot).mpr
    (show z∈N.E \ N.closure ({x,y}:Set P) from ⟨hz,fun h => hzc (mem_clFin.mpr (by simpa using h))⟩)
  have he : insert z ({x,y}:Set P) = {x,y,z} := by
    ext w; simp [or_comm,or_left_comm]
  rwa [he] at h

omit [DecidableEq P] in
lemma singleton_cl_eq (hNx: N.Indep ({x}:Set P)) (hNy: N.Indep ({y}:Set P))
    (hy:y∈clFin N ({x}:Finset P)) :
    clFin N ({y}:Finset P) = clFin N ({x}:Finset P) := by
  apply clFin_eq_of_indep_card (by simpa using hNx) (by simpa using hNy) (by simp)
  simpa using hy

lemma pair_cl_eq (h1:N.Indep ({x,y}:Set P)) (h2:N.Indep ({x,z}:Set P))
    (hxy:x≠y) (hxz:x≠z) (hz:z∈clFin N ({x,y}:Finset P)) :
    clFin N ({x,z}:Finset P) = clFin N ({x,y}:Finset P) := by
  apply clFin_eq_of_indep_card (by simpa using h1) (by simpa using h2) (by simp [hxy,hxz])
  have hx : x∈clFin N ({x,y}:Finset P) :=
    clFin_contains (by simpa using h1.subset_ground) (by simp)
  simpa [Finset.insert_subset_iff] using And.intro hx hz

lemma rank3_outside_pair (hN:N.E=(G.visible inf:Set P))
    (h3:∃ I : Finset P, I.card=3 ∧ N.Indep (I:Set P)) (hxy:x≠y) :
    ∃ z∈G.visible inf, z∉clFin N ({x,y}:Finset P) := by
  by_contra h
  push Not at h
  obtain ⟨J,hJc,hJ⟩ := h3
  have hJs : J ⊆ G.visible inf := by
    rw [← Finset.coe_subset]
    rw [← hN]
    exact hJ.subset_ground
  have hsub : J ⊆ clFin N ({x,y}:Finset P) := fun z hz => h z (hJs hz)
  have hc := indep_card_le_cl hJ hsub
  simp [hJc,hxy] at hc

end Plane
end PlaneDeg
