module
public import GeometryPaths
public import ProjColor
@[expose] public section
namespace PlaneDeg.Plane
open Finset
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) (i : L) (c : P → Fin 3)

def dirLines (d : P) : Finset L := Finset.univ.filter fun l => l≠i ∧ d∈G.pts l
def hasColor (l : L) (a : Fin 3) : Prop := ∃ x∈G.slice (some i) l,c x=a
def pairPalette (l : L) (a b : Fin 3) : Prop := G.hasColor i c l a ∧ G.hasColor i c l b
def allowedColor (d : P) (a : Fin 3) : Prop :=
  ∀ l∈G.dirLines i d, ∀ b e : Fin 3, b≠e → G.pairPalette i c l b e → a=b ∨ a=e

lemma mem_dirLines {d : P} {l : L} : l∈G.dirLines i d ↔ l≠i ∧ d∈G.pts l := by
  simp [dirLines]

lemma dir_card {d : P} (hd:d∈G.pts i) : (G.dirLines i d).card=G.q := by
  have he : G.dirLines i d = (Finset.univ.filter (fun l:L => d∈G.pts l)).erase i := by
    ext l; simp [dirLines]
  rw [he]
  have hm : i∈(Finset.univ.filter fun l :L => d∈G.pts l) := by simp [hd]
  have h := Finset.card_erase_add_one hm
  rw [G.through_card] at h
  omega

lemma dir_through {d x : P} (hd:d∈G.pts i) (hx:x∈G.visible (some i)) :
    ∃ l∈G.dirLines i d,x∈G.slice (some i) l := by
  have hdx : d≠x := fun h => (G.mem_visible_some i x).mp hx (h ▸ hd)
  obtain ⟨l,hdl,hxl⟩ := G.join_exists d x hdx
  have hli : l≠i := fun h => (G.mem_visible_some i x).mp hx (h ▸ hxl)
  exact ⟨l,(G.mem_dirLines i).mpr ⟨hli,hdl⟩,(G.mem_slice).mpr ⟨hxl,hx⟩⟩

lemma dir_unique {d x : P} (hd:d∈G.pts i) {l m:L}
    (hl:l∈G.dirLines i d) (hm:m∈G.dirLines i d)
    (hx:x∈G.slice (some i) l) (hy:x∈G.slice (some i) m) : l=m := by
  have hdx:d≠x := fun h => (G.mem_visible_some i x).mp (G.slice_sub hx) (h ▸ hd)
  exact G.join_unique d x hdx l m ((G.mem_dirLines i).mp hl).2 (G.slice_pts hx)
    ((G.mem_dirLines i).mp hm).2 (G.slice_pts hy)

lemma parallel_disjoint {d:P} (hd:d∈G.pts i) {l m:L}
    (hl:l∈G.dirLines i d) (hm:m∈G.dirLines i d) (hne:l≠m) :
    Disjoint (G.slice (some i) l) (G.slice (some i) m) := by
  rw [Finset.disjoint_left]
  exact fun x hx hy => hne (G.dir_unique i hd hl hm hx hy)

lemma dir_meet {d e:P} (hd:d∈G.pts i) (he:e∈G.pts i) (hde:d≠e)
    {l m:L} (hl:l∈G.dirLines i d) (hm:m∈G.dirLines i e) :
    ∃ x, x∈G.slice (some i) l ∧ x∈G.slice (some i) m := by
  obtain ⟨hli,hdl⟩ := (G.mem_dirLines i).mp hl
  obtain ⟨hmi,hem⟩ := (G.mem_dirLines i).mp hm
  have hlm:l≠m := by
    intro h
    exact hli (G.join_unique d e hde l i hdl (h.symm ▸ hem) hd he)
  obtain ⟨x,hxl,hxm⟩ := G.meet_exists l m hlm
  have hx:x∈G.visible (some i) := by
    apply (G.mem_visible_some i x).mpr
    intro hxi
    exact hde ((G.unique_meet hli hdl hd hxl hxi).trans (G.unique_meet hmi hxm hxi hem he))
  exact ⟨x,(G.mem_slice).mpr ⟨hxl,hx⟩,(G.mem_slice).mpr ⟨hxm,hx⟩⟩

lemma slice_of_dir (hd: d∈G.pts i) (hl:l∈G.dirLines i d) {x:P}
    (hx:x∈G.pts l) (hn:x≠d) : x∈G.slice (some i) l := by
  refine (G.mem_slice).mpr ⟨hx,(G.mem_visible_some i x).mpr ?_⟩
  intro hxi
  exact hn (G.unique_meet ((G.mem_dirLines i).mp hl).1 hx hxi ((G.mem_dirLines i).mp hl).2 hd)

lemma affine_pair_colors (hc:G.rainbowFree (some i) c)
    {l:L} {a b:Fin 3} (hab:a≠b) (hp:G.pairPalette i c l a b) :
    ∀ x∈G.slice (some i) l,c x=a ∨ c x=b := by
  obtain ⟨⟨u,hu,hua⟩,⟨v,hv,hvb⟩⟩ := hp
  intro x hx
  have hr:=hc l (G.inactive_no_mem hx) u hu v hv x hx
  rw [hua,hvb] at hr
  exact hr.elim (fun h=>(hab h).elim) (fun h=>h.imp Eq.symm Eq.symm)

lemma affine_projection {d:P} (hd:d∈G.pts i) {l m:L}
    (hl:l∈G.dirLines i d) (hm:m∈G.dirLines i d) (_hlm:l≠m)
    (z:P) (hz:z∈G.visible (some i)) (hzl:z∉G.slice (some i) l)
    (hzm:z∉G.slice (some i) m) :
    ∃ e : ↥(G.slice (some i) l) ≃ ↥(G.slice (some i) m),
      ∀ x, ∃ p:L, x.val∈G.slice (some i) p ∧ z∈G.slice (some i) p ∧ (e x).val∈G.slice (some i) p := by
  classical
  have hex : ∀ x:↥(G.slice (some i) l), ∃ y:↥(G.slice (some i) m),∃ p:L,
      x.val∈G.slice (some i) p ∧ z∈G.slice (some i) p ∧ y.val∈G.slice (some i) p := by
    intro x
    have hxz:x.val≠z := fun h=>hzl (h ▸ x.property)
    obtain ⟨p,hp,hxp,hzp⟩:=G.join_slice (G.slice_sub x.property) hz hxz
    have hpm:p≠m := fun h=>hzm (h ▸ hzp)
    have hpl:p≠l := fun h=>hzl (h ▸ hzp)
    obtain ⟨y,hyp,hym⟩:=G.meet_exists p m hpm
    have hyd:y≠d := by
      intro h
      have hdx:d≠x.val := fun he=>(G.mem_visible_some i _).mp (G.slice_sub x.property) (he ▸ hd)
      exact hpl (G.join_unique d x.val hdx p l (h ▸ hyp) (G.slice_pts hxp)
        ((G.mem_dirLines i).mp hl).2 (G.slice_pts x.property))
    have hy:=G.slice_of_dir i hd hm hym hyd
    exact ⟨⟨y,hy⟩,p,hxp,hzp,(G.mem_slice).mpr ⟨hyp,G.slice_sub hy⟩⟩
  choose f p hx hpz hy using hex
  have hinj:Function.Injective f := by
    intro x y h
    have hzf:z≠(f x).val := fun he=>hzm (he.symm ▸ (f x).property)
    have he:=G.join_unique z (f x).val hzf (p x) (p y) (G.slice_pts (hpz x))
      (G.slice_pts (hy x)) (G.slice_pts (hpz y)) (G.slice_pts (h.symm ▸ hy y))
    have hpl:p x≠l:=fun hh=>hzl (hh ▸ hpz x)
    apply Subtype.ext
    exact G.unique_meet hpl (G.slice_pts (hx x)) (G.slice_pts x.property)
      (G.slice_pts (he.symm ▸ hx y)) (G.slice_pts y.property)
  have hcard:Fintype.card ↥(G.slice (some i) l)=Fintype.card ↥(G.slice (some i) m) := by
    simp [G.slice_card ((active_some i l).mpr ((G.mem_dirLines i).mp hl).1),
      G.slice_card ((active_some i m).mpr ((G.mem_dirLines i).mp hm).1)]
  have hsur:Function.Surjective f := by
    by_contra h
    exact (ne_of_lt (Fintype.card_lt_of_injective_not_surjective f hinj h)) hcard
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩,fun x=>⟨p x,hx x,hpz x,hy x⟩⟩

end PlaneDeg.Plane
