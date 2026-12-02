module
public import FajtPairLower
public import TypeContradiction
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

theorem support_three_false (H:AnchorFacts G U) {a x y z:V}
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hx:x∈anchorSupport G U a) (hy:y∈anchorSupport G U a)
    (hz:z∈anchorSupport G U a) : False := by
  have hsub : ({x,y,z}:Finset V)⊆anchorSupport G U a := by
    intro b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl <;> assumption
  have hc := Finset.card_le_card hsub
  simp [hxy,hxz,hyz] at hc
  have := H.support_le a
  omega

theorem three_adj_false (H:AnchorFacts G U) {a x y z:V}
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hx:x∈U) (hy:y∈U) (hz:z∈U)
    (ha1:G.Adj a x) (ha2:G.Adj a y) (ha3:G.Adj a z) : False :=
  support_three_false H hxy hxz hyz
    (support_mem.mpr ⟨hx,Or.inr ha1⟩)
    (support_mem.mpr ⟨hy,Or.inr ha2⟩)
    (support_mem.mpr ⟨hz,Or.inr ha3⟩)

theorem private_shared_noedge (hT:Tight G) (hU:MaxInd G U)
    {l u v x a:V} (hl:l∈U) (hu:u∈U) (hv:v∈U)
    (hlu:l≠u) (hlv:l≠v) (huv:u≠v)
    (hx:x∈privateClass G U l) (ha:a∈sharedClass G U u v) : ¬G.Adj a x := by
  intro hax

  have hU' := private_swap hU hl hx
  have hA := shared_adj_anchors hU.1 huv ha
  have hxu : x≠u := by
    intro he; subst x
    have hs := support_anchor hU.1 hu
    rw [mem_private.mp hx] at hs
    exact hlu (by simpa using hs)
  have hxv : x≠v := by
    intro he; subst x
    have hs := support_anchor hU.1 hv
    rw [mem_private.mp hx] at hs
    exact hlv (by simpa using hs)
  exact three_adj_false (tight_anchor_facts hT hU') hxu hxv huv
    (by simp) (by simp [hu,Ne.symm hlu]) (by simp [hv,Ne.symm hlv]) hax hA.1 hA.2

theorem shared_shared_noedge (hT:Tight G) (hU:MaxInd G U)
    {u v l k a b:V} (hu:u∈U) (hv:v∈U) (hl:l∈U) (hk:k∈U)
    (huv:u≠v) (hlk:l≠k) (hul:u≠l) (huk:u≠k) (hvl:v≠l) (hvk:v≠k)
    (ha:a∈sharedClass G U u v) (hb:b∈sharedClass G U l k) :
    ¬G.Adj b a := by
  intro hba
  obtain ⟨x,hx⟩ := type_nonempty (tight_anchor_facts hT hU) hu huv ha
  obtain ⟨hxp,hxn⟩ := mem_type.mp hx
  have hU' := shared_swap hU hu hv huv ha hxp (fun h=>hxn (G.adj_symm h))
  have hbA := shared_adj_anchors hU.1 hlk hb
  have hal:a≠l := fun he=>shared_anchor_ne hU.1 huv ha (he.symm ▸ hl)
  have hak:a≠k := fun he=>shared_anchor_ne hU.1 huv ha (he.symm ▸ hk)
  exact three_adj_false (tight_anchor_facts hT hU') hal hak hlk
    (by simp) (by simp [hl,Ne.symm hul,Ne.symm hvl])
    (by simp [hk,Ne.symm huk,Ne.symm hvk]) hba hbA.1 hbA.2

theorem type_cross_subset (hT:Tight G) (hU:MaxInd G U)
    {u v z a b:V} (hu:u∈U) (hv:v∈U) (hz:z∈U)
    (huv:u≠v) (huz:u≠z) (hvz:v≠z)
    (ha:a∈sharedClass G U u v) (hb:b∈sharedClass G U u z)
    (hab:G.Adj a b) : sharedType G U u a⊆sharedType G U u b := by
  intro x hx
  obtain ⟨hxp,hxn⟩ := mem_type.mp hx
  refine mem_type.mpr ⟨hxp,?_⟩
  intro hbx
  have hU' := shared_swap hU hu hv huv ha hxp (fun h=>hxn (G.adj_symm h))
  have hxa : x≠a := fun he=>Finset.disjoint_left.mp (private_shared_disjoint u u v huv) (he ▸ hxp) ha
  have hxz : x≠z := by
    intro he; subst x
    have hs := support_anchor hU.1 hz
    rw [mem_private.mp hxp] at hs
    exact huz (by simpa using hs)
  have haz:a≠z := fun he=>shared_anchor_ne hU.1 huv ha (he.symm ▸ hz)
  exact three_adj_false (tight_anchor_facts hT hU') hxa hxz haz
    (by simp) (by simp) (by simp [hz,Ne.symm huz,Ne.symm hvz])
    hbx (G.adj_symm hab) (shared_adj_anchors hU.1 huz hb).2

theorem type_cross_eq (hT:Tight G) (hU:MaxInd G U)
    {u v z a b:V} (hu:u∈U) (hv:v∈U) (hz:z∈U)
    (huv:u≠v) (huz:u≠z) (hvz:v≠z)
    (ha:a∈sharedClass G U u v) (hb:b∈sharedClass G U u z)
    (hab:G.Adj a b) : sharedType G U u a=sharedType G U u b :=
  Finset.Subset.antisymm (type_cross_subset hT hU hu hv hz huv huz hvz ha hb hab)
    (type_cross_subset hT hU hu hz hv huz huv hvz.symm hb ha (G.adj_symm hab))

theorem shared_pair_ne {u v z a b:V} (h:v≠z)
    (huv:u≠v) (_huz:u≠z)
    (ha:a∈sharedClass G U u v) (hb:b∈sharedClass G U u z) : a≠b := by
  intro he
  subst b
  have hs := (mem_shared.mp ha).symm.trans (mem_shared.mp hb)
  have hv : v∈({u,z}:Finset V) := by rw [←hs]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  exact hv.elim (fun he=>huv he.symm) h

theorem type_cross_inter_adj (hT:Tight G) (hU:MaxInd G U)
    {u v z a b x:V} (hu:u∈U) (hv:v∈U) (hz:z∈U)
    (huv:u≠v) (huz:u≠z) (hvz:v≠z)
    (ha:a∈sharedClass G U u v) (hb:b∈sharedClass G U u z)
    (hxa:x∈sharedType G U u a) (hxb:x∈sharedType G U u b) :
    G.Adj a b := by
  by_contra hab
  obtain ⟨hxp,hxn⟩ := mem_type.mp hxa
  have hbn := (mem_type.mp hxb).2
  have hxab:x≠a := fun he=>Finset.disjoint_left.mp (private_shared_disjoint u u v huv) (he ▸ hxp) ha
  have hxbb:x≠b := fun he=>Finset.disjoint_left.mp (private_shared_disjoint u u z huz) (he ▸ hxp) hb
  have habn:a≠b := shared_pair_ne hvz huv huz ha hb
  let R:Finset V:={u,v,z}
  let B:Finset V:={x,a,b}
  have hR : R⊆U := by
    intro y hy
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  have hB : Independent G B := independent_triple (fun h=>hxn (G.adj_symm h))
    (fun h=>hbn (G.adj_symm h)) hab
  have hs : ∀ y∈B,anchorSupport G U y⊆R := by
    intro y hy
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · rw [mem_private.mp hxp]; simp [R]
    · rw [mem_shared.mp ha]; simp [R]
    · rw [mem_shared.mp hb]; simp [R]
  have hcard:B.card=R.card := by simp [B,R,hxab,hxbb,habn,huv,huz,hvz]
  have hU' := replace_max hU R B hR hB hs hcard
  have hux : u≠x := by
    intro he; subst x
    exact hxn (shared_adj_anchors hU.1 huv ha).1
  have huxA := private_clique hU hu u (private_anchor hU.1 hu) x hxp hux
  exact three_adj_false (tight_anchor_facts hT hU') hxab hxbb habn
    (by simp [B]) (by simp [B]) (by simp [B])
    huxA (G.adj_symm (shared_adj_anchors hU.1 huv ha).1)
    (G.adj_symm (shared_adj_anchors hU.1 huz hb).1)

theorem type_cross_iff (hT:Tight G) (hU:MaxInd G U)
    {u v z a b:V} (hu:u∈U) (hv:v∈U) (hz:z∈U)
    (huv:u≠v) (huz:u≠z) (hvz:v≠z)
    (ha:a∈sharedClass G U u v) (hb:b∈sharedClass G U u z) :
    G.Adj a b ↔ sharedType G U u a=sharedType G U u b := by
  constructor
  · exact type_cross_eq hT hU hu hv hz huv huz hvz ha hb
  · intro he
    obtain ⟨x,hx⟩ := type_nonempty (tight_anchor_facts hT hU) hu huv ha
    exact type_cross_inter_adj hT hU hu hv hz huv huz hvz ha hb hx (he ▸ hx)

theorem type_cross_disjoint (hT:Tight G) (hU:MaxInd G U)
    {u v z a b:V} (hu:u∈U) (hv:v∈U) (hz:z∈U)
    (huv:u≠v) (huz:u≠z) (hvz:v≠z)
    (ha:a∈sharedClass G U u v) (hb:b∈sharedClass G U u z)
    (hne:sharedType G U u a≠sharedType G U u b) :
    Disjoint (sharedType G U u a) (sharedType G U u b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((type_cross_iff hT hU hu hv hz huv huz hvz ha hb).mp
    (type_cross_inter_adj hT hU hu hv hz huv huz hvz ha hb hx hy))

end Fajtlowicz
