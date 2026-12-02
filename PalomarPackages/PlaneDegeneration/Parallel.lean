module
public import Config
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) {inf : Option L} {M N : Matroid P}
variable {p : P}

lemma rank3_outside_point (hN:N.E=(G.visible inf:Set P)) (h3:hasThree N) :
    ∃ x∈G.visible inf, x∉point N p := by
  by_contra h
  push Not at h
  obtain ⟨I,hIc,hI⟩ := h3
  have hIs : I⊆G.visible inf := Finset.coe_subset.mp (hN ▸ hI.subset_ground)
  have hs : I⊆point N p := fun x hx => h x (hIs hx)
  have hh := indep_card_le_cl hI hs
  simp [hIc] at hh

lemma flat_same_if_orig_line (hbig:1<(point N p).card) {x y:P} {l m:L}
    (hFx:flat N p x=G.slice inf l) (hFy:flat N p y=G.slice inf m) :
    flat N p x=flat N p y := by
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hbig
  have ha1 : a∈G.slice inf l := hFx ▸ point_sub_flat ha
  have hb1 : b∈G.slice inf l := hFx ▸ point_sub_flat hb
  have ha2 : a∈G.slice inf m := hFy ▸ point_sub_flat ha
  have hb2 : b∈G.slice inf m := hFy ▸ point_sub_flat hb
  rw [hFx,hFy,G.unique_slice hab ha1 hb1 ha2 hb2]

theorem parallel_config (hv:G.valid inf) (hColor:G.ColorTheorem inf)
    (hM:G.orig inf M) (hNM:weakLE N M) (hN:N.E=(G.visible inf:Set P))
    (hl:G.loopless inf N) (h3:hasThree N) (hp:p∈G.visible inf) (hbig:1<(point N p).card) :
    G.config inf N := by
  classical
  by_contra hbad
  have hpp := G.mem_point_of_visible hN hp
  have shape : ∀ x∈G.visible inf, x∉point N p →
      flat N p x\point N p={x} ∨ ∃ l:L, active inf l ∧ flat N p x=G.slice inf l := by
    intro x hx hxp
    have hpx : p≠x := fun he => hxp (he ▸ hpp)
    have hs := G.flag_shape hColor hM hNM hN hl h3 hp hx hxp hbig
    rcases hs with ⟨b,hb,he⟩ | ⟨z,hz⟩ | ⟨z,hz⟩ | ⟨b,hb,he⟩ | ⟨b,hb,he⟩
    · exact False.elim (hbad (G.config_point hN hl hp hb he))
    · left
      have hh : x∈flat N p x\point N p := Finset.mem_sdiff.mpr ⟨G.mem_flat_right hN hp hx,hxp⟩
      rw [hz,Finset.mem_singleton] at hh
      subst z
      exact hz
    · exact False.elim (hbad (G.config_coloop hpx hz))
    · exact False.elim (hbad (G.config_giant hv hM hNM hN hl h3 hp hx hxp hb he))
    · exact Or.inr ⟨b,hb,he⟩
  have singles : ∀ {x y:P}, x∈G.visible inf → y∈G.visible inf →
      x∉point N p → y∉point N p →
      flat N p x\point N p={x} → flat N p y\point N p={y} → x=y := by
    intro x y hx hy hxp hyp hX hY
    by_contra hxy
    exact hbad (G.config_two_singleton hv hM hNM hN hl hp hx hy hxp hyp hxy hX hY)
  have comp_single {x y:P} (hx:x∈G.visible inf) (_hy:y∈G.visible inf)
      (hxp:x∉point N p) (_hyp:y∉point N p)
      (hX:flat N p x\point N p={x}) {b:L} (hY:flat N p y=G.slice inf b)
      (hxY:x∉flat N p y) : G.visible inf\flat N p y={x} := by
    ext z
    simp only [Finset.mem_sdiff,Finset.mem_singleton]
    refine ⟨?_,fun hz => hz.symm ▸ ⟨hx,hxY⟩⟩
    intro hz
    have hzp : z∉point N p := fun h => hz.2 (point_sub_flat h)
    rcases shape z hz.1 hzp with hZ|⟨c,_hc,hZ⟩
    · exact singles hz.1 hx hzp hxp hZ hX
    · have he := G.flat_same_if_orig_line hbig hZ hY
      exact False.elim (hz.2 (he ▸ G.mem_flat_right hN hp hz.1))
  obtain ⟨x,hx,hxp⟩ := G.rank3_outside_point hN h3 (p:=p)
  have hpx : p≠x := fun he => hxp (he ▸ hpp)
  obtain ⟨y,hy,hyF⟩ := G.rank3_outside_pair hN h3 hpx
  have hyp : y∉point N p := fun h => hyF (point_sub_flat h)
  have hpy : p≠y := fun he => hyp (he ▸ hpp)
  have hxy : x≠y := fun he => hyF (he ▸ G.mem_flat_right hN hp hx)
  rcases shape x hx hxp with hX|⟨b,_hb,hX⟩ <;> rcases shape y hy hyp with hY|⟨c,_hc,hY⟩
  · exact hxy (singles hx hy hxp hyp hX hY)
  · have hxF : x∉flat N p y := by
      intro hi
      have he := G.flat_eq_of_mem hN hl hp hy hyp hi hxp
      apply hyF
      change y∈flat N p x
      rw [he]
      exact G.mem_flat_right hN hp hy
    exact hbad (G.config_coloop hpy (comp_single hx hy hxp hyp hX hY hxF))
  · exact hbad (G.config_coloop hpx (comp_single hy hx hyp hxp hY hX hyF))
  · have he := G.flat_same_if_orig_line hbig hX hY
    apply hyF
    change y∈flat N p x
    rw [he]
    exact G.mem_flat_right hN hp hy
end PlaneDeg.Plane
