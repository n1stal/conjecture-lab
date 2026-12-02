module
public import Flag
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) {inf : Option L} {M N : Matroid P}
variable {p x y : P} {b : L}

def lineConfig (inf:Option L) (N:Matroid P) : Prop :=
  ∃ b:L, active inf b ∧ ∀ u∈G.visible inf\G.slice inf b,
    ∀ v∈G.visible inf\G.slice inf b, u≠v → ¬ N.Indep ({u,v}:Set P)
def coloopConfig (inf:Option L) (N:Matroid P) : Prop :=
  ∃ x y e:P, x≠y ∧ e∈G.visible inf ∧ G.visible inf\flat N x y={e}
def config (inf:Option L) (N:Matroid P) : Prop := G.lineConfig inf N ∨ G.coloopConfig inf N

lemma config_point (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N) (hp:p∈G.visible inf)
    (hb:active inf b) (he:point N p=G.visible inf\G.slice inf b) : G.config inf N := by
  left
  refine ⟨b,hb,fun u hu v hv hne => ?_⟩
  exact G.point_pair_dep hN hl hp (he.symm ▸ hu) (he.symm ▸ hv) hne
lemma config_coloop (hne:p≠x) (he:G.visible inf\flat N p x={y}) : G.config inf N := by
  right
  have hy : y∈G.visible inf\flat N p x := by rw [he]; simp
  exact ⟨p,x,y,hne,(Finset.mem_sdiff.mp hy).1,he⟩

lemma pair_flat_eq_inside (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p)
    {u v:P} (hu:u∈flat N p x) (hv:v∈flat N p x) (huv:u≠v)
    (hi:N.Indep ({u,v}:Set P)) : flat N u v=flat N p x := by
  have hpp := G.mem_point_of_visible hN hp
  have hpx : p≠x := fun he => hxp (he ▸ hpp)
  have hpxI := (G.pair_iff_not_mem_point hN hl hp hx hpx).mpr hxp
  apply clFin_eq_of_indep_card (by simpa using hpxI) (by simpa using hi) (by simp [hpx,huv])
  intro w hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl <;> assumption

lemma config_giant (hvalid:G.valid inf) (hM:G.orig inf M) (hNM:weakLE N M)
    (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N) (h3:hasThree N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p)
    (hb:active inf b) (hbig:flat N p x\point N p=G.visible inf\G.slice inf b) : G.config inf N := by
  classical
  have hpp := G.mem_point_of_visible hN hp
  have hpx : p≠x := fun he => hxp (he ▸ hpp)
  have hE : ∀ u, G.exterior inf b u → u∈flat N p x := by
    intro u hu
    have he : u∈G.visible inf\G.slice inf b := Finset.mem_sdiff.mpr hu
    rw [← hbig] at he
    exact (Finset.mem_sdiff.mp he).1
  have hH : G.visible inf\flat N p x ⊆ G.slice inf b := by
    intro u hu
    by_contra hn
    exact (Finset.mem_sdiff.mp hu).2 (hE u ⟨(Finset.mem_sdiff.mp hu).1,hn⟩)
  obtain ⟨z,hz,hzf⟩ := G.rank3_outside_pair hN h3 hpx
  let H := G.visible inf\flat N p x
  have hzH : z∈H := Finset.mem_sdiff.mpr ⟨hz,hzf⟩
  by_cases hone : H={z}
  · exact G.config_coloop hpx hone
  · have hcard : 1 < H.card := by
      by_contra hn
      have hle : H.card≤1 := by omega
      have he := Finset.card_le_one.mp hle z hzH
      apply hone
      ext u
      simp only [Finset.mem_singleton]
      exact ⟨fun hu => (he u hu).symm,fun h => h.symm ▸ hzH⟩
    obtain ⟨a,c,ha,hc,hac⟩ := Finset.one_lt_card_iff.mp hcard
    have haB := hH ha
    have hcB := hH hc
    have haF := (Finset.mem_sdiff.mp ha).2
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hstep : ∀ {u v:P}, G.pencilStep inf b a c u v → point N u=point N v := by
      intro u v hs
      rcases hs with ⟨hu,hv,hs⟩
      by_cases huv : u=v
      · rw [huv]
      · have hdep : ¬ N.Indep ({u,v}:Set P) := by
          intro hi
          have he := G.pair_flat_eq_inside hN hl hp hx hxp (hE u hu) (hE v hv) huv hi
          rcases hs with ⟨l,_hl,hal,hul,hvl⟩ | ⟨l,_hl,hcl,hul,hvl⟩
          · have hh := G.line_in_cl hM hNM hN huv hi hul hvl hal
            change a∈flat N u v at hh
            rw [he] at hh
            exact haF hh
          · have hh := G.line_in_cl hM hNM hN huv hi hul hvl hcl
            change c∈flat N u v at hh
            rw [he] at hh
            exact hcF hh
        have hvP : v∈point N u := by
          by_contra hn
          exact hdep ((G.pair_iff_not_mem_point hN hl hu.1 hv.1 huv).mpr hn)
        exact (G.point_eq_of_mem hN hl hu.1 hvP).symm
    have pathEq : ∀ {u v:P}, Relation.ReflTransGen (G.pencilStep inf b a c) u v → point N u=point N v := by
      intro u v h
      induction h with
      | refl => rfl
      | tail h' hs ih => exact ih.trans (hstep hs)
    left
    refine ⟨b,hb,fun u hu v hv huv => ?_⟩
    have hue : G.exterior inf b u := Finset.mem_sdiff.mp hu
    have hve : G.exterior inf b v := Finset.mem_sdiff.mp hv
    have path := G.exterior_connected hvalid hb haB hcB hac u v hue hve
    have he : point N u=point N v := pathEq path
    have hvP : v∈point N u := he.symm ▸ G.mem_point_of_visible hN hve.1
    exact fun hi => ((G.pair_iff_not_mem_point hN hl hue.1 hve.1 huv).mp hi) hvP

lemma config_two_singleton (hvalid:G.valid inf) (hM:G.orig inf M) (hNM:weakLE N M)
    (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hy:y∈G.visible inf)
    (hxp:x∉point N p) (hyp:y∉point N p) (hxy:x≠y)
    (hX:flat N p x\point N p={x}) (hY:flat N p y\point N p={y}) : G.config inf N := by
  classical
  have hpp := G.mem_point_of_visible hN hp
  have hyFx : y∉flat N p x := by
    intro hh
    have h := Finset.mem_sdiff.mpr ⟨hh,hyp⟩
    rw [hX,Finset.mem_singleton] at h
    exact hxy h.symm
  obtain ⟨b,hb,hxb,hyb⟩ := G.join_slice hx hy hxy
  have hP : ∀ u∈point N p, G.exterior inf b u := by
    intro u hu
    refine ⟨G.point_sub hN hu,fun hub => ?_⟩
    obtain ⟨hi,he⟩ := G.flat_eq_by_pair hN hl hp hx hxp hu (G.mem_flat_right hN hp hx) hxp
    have huF : y∉flat N u x := by rw [he]; exact hyFx
    have hti := triple_indep_of_outside hi (by simpa [hN] using hy) huF
    have hux : u≠x := fun h => hxp (h ▸ hu)
    have huy : u≠y := fun h => hyp (h ▸ hu)
    exact G.triple_not_indep_of_line hM hux huy hxy hub hxb hyb (hNM _ hti)
  have hstep : ∀ {u v:P}, G.pencilStep inf b x y u v → u∈point N p → v∈point N p := by
    intro u v hs hu
    rcases hs with ⟨_,hv,hs⟩
    rcases hs with ⟨l,_hl,hxl,hul,hvl⟩ | ⟨l,_hl,hyl,hul,hvl⟩
    · obtain ⟨hi,he⟩ := G.flat_eq_by_pair hN hl hp hx hxp hu (G.mem_flat_right hN hp hx) hxp
      have hux : u≠x := fun h => hxp (h ▸ hu)
      have hf := G.line_in_cl hM hNM hN hux hi hul hxl hvl
      change v∈flat N u x at hf
      rw [he] at hf
      by_contra hvP
      have hh := Finset.mem_sdiff.mpr ⟨hf,hvP⟩
      rw [hX,Finset.mem_singleton] at hh
      exact hv.2 (hh.symm ▸ hxb)
    · obtain ⟨hi,he⟩ := G.flat_eq_by_pair hN hl hp hy hyp hu (G.mem_flat_right hN hp hy) hyp
      have huy : u≠y := fun h => hyp (h ▸ hu)
      have hf := G.line_in_cl hM hNM hN huy hi hul hyl hvl
      change v∈flat N u y at hf
      rw [he] at hf
      by_contra hvP
      have hh := Finset.mem_sdiff.mpr ⟨hf,hvP⟩
      rw [hY,Finset.mem_singleton] at hh
      exact hv.2 (hh.symm ▸ hyb)
  have pathMem : ∀ v:P, Relation.ReflTransGen (G.pencilStep inf b x y) p v → v∈point N p := by
    intro v h
    induction h with
    | refl => exact hpp
    | tail h' hs ih => exact hstep hs ih
  have he : point N p=G.visible inf\G.slice inf b := by
    ext v
    constructor
    · exact fun hv => Finset.mem_sdiff.mpr (hP v hv)
    · intro hv
      have path := G.exterior_connected hvalid hb hxb hyb hxy p v (hP p hpp) (Finset.mem_sdiff.mp hv)
      exact pathMem v path
  exact G.config_point hN hl hp hb he
end PlaneDeg.Plane
