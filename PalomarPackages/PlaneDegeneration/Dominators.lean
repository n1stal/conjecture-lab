module
public import MatroidBridge
@[expose] public section
namespace PlaneDeg
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
namespace Plane
variable (G : Plane P L) {inf : Option L} {M N : Matroid P}

omit [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] in
lemma indep_pair_of_mem {I : Finset P} {u v : P} (hI : N.Indep (I : Set P))
    (hu : u ∈ I) (hv : v ∈ I) : N.Indep ({u,v} : Set P) := by
  apply hI.subset
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> assumption

lemma orig_line_cap (hM : G.orig inf M) {I : Finset P} (hI : M.Indep (I : Set P))
    (b : L) (hb : active inf b) : (I ∩ G.slice inf b).card ≤ 2 := by
  have hind : M.Indep ((I ∩ G.slice inf b : Finset P) : Set P) :=
    hI.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
  rcases ((hM.2 _).mp hind).2 with h | h
  · exact h
  · exact False.elim (h.2 b hb Finset.inter_subset_right)

lemma dom_parallel_outside (hM : G.orig inf M) (hNM : weakLE N M)
    (_hN : N.E = (G.visible inf : Set P)) (b : L) (hb : active inf b)
    (hp : ∀ u v, u ∈ G.visible inf \ G.slice inf b → v ∈ G.visible inf \ G.slice inf b → u ≠ v → ¬ N.Indep ({u,v} : Set P)) :
    ∀ I : Finset P, N.Indep (I : Set P) → G.tagIndep inf (.line b) I := by
  intro I hI
  have hMI := hNM _ hI
  have hground := G.orig_ground_subset hM hMI
  refine ⟨hground,G.orig_line_cap hM hMI b hb,?_⟩
  by_contra h
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (I \ G.slice inf b).card)
  have hu' := Finset.mem_sdiff.mp hu
  have hv' := Finset.mem_sdiff.mp hv
  exact hp u v (Finset.mem_sdiff.mpr ⟨hground hu'.1,hu'.2⟩)
    (Finset.mem_sdiff.mpr ⟨hground hv'.1,hv'.2⟩) huv (indep_pair_of_mem hI hu'.1 hv'.1)

lemma dom_point_complement (hM : G.orig inf M) (hNM : weakLE N M)
    (hN : N.E = (G.visible inf : Set P)) (b : L) (hb : active inf b)
    {p : P} (he : clFin N ({p} : Finset P) = G.visible inf \ G.slice inf b) :
    ∀ I : Finset P, N.Indep (I : Set P) → G.tagIndep inf (.line b) I := by
  apply G.dom_parallel_outside hM hNM hN b hb
  intro u v hu hv huv hi
  have hsub : ({u,v}:Finset P) ⊆ clFin N ({p}:Finset P) := by
    rw [he]
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hc := indep_card_le_cl (by simpa using hi) hsub
  simp [huv] at hc

lemma dom_coloop (hM : G.orig inf M) (hNM : weakLE N M)
    (hN : N.E = (G.visible inf : Set P)) {x y : P} (hxy : x ≠ y) (e : P)
    (he : G.visible inf \ clFin N ({x,y} : Finset P) = {e}) :
    ∀ I : Finset P, N.Indep (I : Set P) → G.tagIndep inf (.coloop e) I := by
  have hem : e ∈ G.visible inf \ clFin N ({x,y}:Finset P) := by rw [he]; simp
  have heout := (Finset.mem_sdiff.mp hem).2
  intro I hI
  have hground := G.orig_ground_subset hM (hNM _ hI)
  have hsub : I.erase e ⊆ clFin N ({x,y}:Finset P) := by
    intro u hu
    have hue := Finset.mem_erase.mp hu
    by_contra hut
    have h := Finset.mem_sdiff.mpr ⟨hground hue.2,hut⟩
    change u ∈ G.visible inf \ clFin N ({x,y}:Finset P) at h
    rw [he] at h
    exact hue.1 (Finset.mem_singleton.mp h)
  have hI' : N.Indep ((I.erase e : Finset P) : Set P) :=
    hI.subset (Finset.coe_subset.mpr (Finset.erase_subset e I))
  refine ⟨hground,?_,?_⟩
  · have hc := indep_card_le_cl hI' hsub
    simpa [hxy] using hc
  · intro u hu v hv huv hcol
    obtain ⟨l,_,hel,hul,hvl⟩ := hcol
    have hij := indep_pair_of_mem hI' hu hv
    have hpair : ({u,v}:Finset P) ⊆ clFin N ({x,y}:Finset P) := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hsub hu
      · exact hsub hv
    have hcl := clFin_mono_closed hpair
    exact heout (hcl (G.line_in_cl hM hNM hN huv hij hul hvl hel))

lemma dom_loop (hM : G.orig inf M) (hNM : weakLE N M) (e : P)
    (he : ¬ N.Indep ({e} : Set P)) :
    ∀ I : Finset P, N.Indep (I : Set P) → G.tagIndep inf (.loop e) I := by
  intro I hI
  have horig := (hM.2 I).mp (hNM _ hI)
  refine ⟨horig.1,?_,horig⟩
  intro hmem
  apply he
  exact hI.subset (by simpa using hmem)

lemma dom_uniform (hM : G.orig inf M) (hNM : weakLE N M)
    (h3 : ¬ ∃ I : Finset P, I.card = 3 ∧ N.Indep (I : Set P)) :
    ∀ I : Finset P, N.Indep (I : Set P) → G.tagIndep inf .uniform I := by
  intro I hI
  have hMI := hNM _ hI
  refine ⟨G.orig_ground_subset hM hMI,?_⟩
  have hc := G.orig_indep_size hM hMI
  by_contra he
  exact h3 ⟨I,by omega,hI⟩

end Plane
end PlaneDeg
