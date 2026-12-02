module
public import FajtPartitionBase
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

noncomputable def anchorBlock (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) (u:V) : Finset V := by
  classical
  exact Finset.univ.filter (fun a=>∀ v∈anchorSupport G U a,anchorRel G U u v)

@[simp] theorem mem_block {u a:V} :
    a∈anchorBlock G U u ↔ ∀v∈anchorSupport G U a,anchorRel G U u v := by
  classical simp [anchorBlock]

theorem block_eq_private (hU:MaxInd G U) {u:V}
    (hn:∀v∈U,u≠v→sharedClass G U u v=∅) :
    anchorBlock G U u=privateClass G U u := by
  ext a
  rw [mem_block,mem_private]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := maxInd_support_nonempty hU a
    have hrel : ∀w∈anchorSupport G U a,w=u := by
      intro w hw
      by_contra he
      rcases h w hw with hh|hh
      · exact he hh.symm
      · rw [hn w (support_mem.mp hw).1 (Ne.symm he)] at hh
        exact Finset.not_nonempty_empty hh
    apply Finset.Subset.antisymm
    · intro w hw; exact Finset.mem_singleton.mpr (hrel w hw)
    · intro w hw
      have he := hrel v hv
      rw [Finset.mem_singleton] at hw
      simpa [he,hw] using hv
  · intro h v hv
    rw [h,Finset.mem_singleton] at hv
    exact Or.inl hv.symm

theorem block_eq_pair (hT:Tight G) (hU:MaxInd G U) {u v:V}
    (hu:u∈U) (hv:v∈U) (huv:u≠v) (hp:(sharedClass G U u v).Nonempty) :
    anchorBlock G U u=pairBlock G U u v := by
  ext a
  rw [mem_block,mem_pairBlock hU]
  constructor
  · intro h w hw
    rcases h w hw with he|he
    · simp [he]
    · by_cases hwu:w=u
      · simp [hwu]
      · by_cases hwv:w=v
        · simp [hwv]
        · exact False.elim (no_two_positive_incident hT hU hu hv (support_mem.mp hw).1
            huv (Ne.symm hwu) (Ne.symm hwv) hp he)
  · intro hs w hw
    have he : w=u∨w=v := by simpa using hs hw
    exact he.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr (h.symm ▸ hp))

theorem block_anchor (hU:MaxInd G U) {u:V} (hu:u∈U) : u∈anchorBlock G U u := by
  rw [mem_block,support_anchor hU.1 hu]
  intro v hv
  exact Or.inl (Finset.mem_singleton.mp hv).symm

theorem block_eq_of_rel (hT:Tight G) (hU:MaxInd G U) {u v:V} (hu:u∈U) (hv:v∈U)
    (h:anchorRel G U u v) : anchorBlock G U u=anchorBlock G U v := by
  ext a
  simp only [mem_block]
  constructor
  · intro ha w hw
    exact anchorRel_trans hT hU hv hu (support_mem.mp hw).1 (anchorRel_symm h) (ha w hw)
  · intro ha w hw
    exact anchorRel_trans hT hU hu hv (support_mem.mp hw).1 h (ha w hw)

theorem blocks_inter_eq (hT:Tight G) (hU:MaxInd G U) {u v a:V} (hu:u∈U) (hv:v∈U)
    (ha:a∈anchorBlock G U u) (hb:a∈anchorBlock G U v) :
    anchorBlock G U u=anchorBlock G U v := by
  obtain ⟨w,hw⟩ := maxInd_support_nonempty hU a
  have hh := anchorRel_trans hT hU hu (support_mem.mp hw).1 hv
    (mem_block.mp ha w hw) (anchorRel_symm (mem_block.mp hb w hw))
  exact block_eq_of_rel hT hU hu hv hh

theorem cross_support_unrelated (hT:Tight G) (hU:MaxInd G U) {u a b x y:V} (hu:u∈U)
    (ha:a∈anchorBlock G U u) (hb:b∉anchorBlock G U u)
    (hx:x∈anchorSupport G U a) (hy:y∈anchorSupport G U b) :
    ¬anchorRel G U x y := by
  intro h
  have hxy := anchorRel_trans hT hU hu (support_mem.mp hx).1 (support_mem.mp hy).1
    (mem_block.mp ha x hx) h
  apply hb
  rw [mem_block]
  intro z hz
  exact anchorRel_trans hT hU hu (support_mem.mp hy).1 (support_mem.mp hz).1 hxy
    (support_related (tight_anchor_facts hT hU) hy hz)

theorem block_noedge (hT:Tight G) (hU:MaxInd G U) {u a b:V} (hu:u∈U)
    (ha:a∈anchorBlock G U u) (hb:b∉anchorBlock G U u) : ¬G.Adj a b := by
  have hcross : ∀ {x y:V},x∈anchorSupport G U a→y∈anchorSupport G U b→¬anchorRel G U x y :=
    fun hx hy=>cross_support_unrelated hT hU hu ha hb hx hy
  have H := tight_anchor_facts hT hU
  rcases support_cases H a with h|h <;> rcases support_cases H b with h'|h'
  · obtain ⟨x,hx,hax⟩ := h
    obtain ⟨y,hy,hby⟩ := h'
    have hxs : x∈anchorSupport G U a := by simp [mem_private.mp hax]
    have hys : y∈anchorSupport G U b := by simp [mem_private.mp hby]
    have hn := hcross hxs hys
    exact zero_pair_noedge hT hU hx hy (fun hh=>hn (Or.inl hh))
      (Finset.not_nonempty_iff_eq_empty.mp (fun hh=>hn (Or.inr hh))) hax hby
  · obtain ⟨x,hx,hax⟩ := h
    obtain ⟨y,hy,z,hz,hyz,hby⟩ := h'
    have hxs : x∈anchorSupport G U a := by simp [mem_private.mp hax]
    have hys : y∈anchorSupport G U b := by simp [mem_shared.mp hby]
    have hzs : z∈anchorSupport G U b := by simp [mem_shared.mp hby]
    exact fun hh=>private_shared_noedge hT hU hx hy hz
      (fun hh=>hcross hxs hys (Or.inl hh)) (fun hh=>hcross hxs hzs (Or.inl hh))
      hyz hax hby (G.adj_symm hh)
  · obtain ⟨x,hx,z,hz,hxz,hax⟩ := h
    obtain ⟨y,hy,hby⟩ := h'
    have hxs : x∈anchorSupport G U a := by simp [mem_shared.mp hax]
    have hzs : z∈anchorSupport G U a := by simp [mem_shared.mp hax]
    have hys : y∈anchorSupport G U b := by simp [mem_private.mp hby]
    exact private_shared_noedge hT hU hy hx hz
      (fun hh=>hcross hxs hys (Or.inl hh.symm)) (fun hh=>hcross hzs hys (Or.inl hh.symm))
      hxz hby hax
  · obtain ⟨x,hx,z,hz,hxz,hax⟩ := h
    obtain ⟨y,hy,w,hw,hyw,hby⟩ := h'
    have hxs : x∈anchorSupport G U a := by simp [mem_shared.mp hax]
    have hzs : z∈anchorSupport G U a := by simp [mem_shared.mp hax]
    have hys : y∈anchorSupport G U b := by simp [mem_shared.mp hby]
    have hws : w∈anchorSupport G U b := by simp [mem_shared.mp hby]
    exact fun hh=>shared_shared_noedge hT hU hx hz hy hw hxz hyw
      (fun hh=>hcross hxs hys (Or.inl hh)) (fun hh=>hcross hxs hws (Or.inl hh))
      (fun hh=>hcross hzs hys (Or.inl hh)) (fun hh=>hcross hzs hws (Or.inl hh))
      hax hby (G.adj_symm hh)

noncomputable def blockFamily (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) : Finset (Finset V) :=
  U.image (anchorBlock G U)

theorem block_cover (hT:Tight G) (hU:MaxInd G U) :
    (blockFamily G U).biUnion id=Finset.univ := by
  ext a
  simp only [Finset.mem_univ,iff_true]
  obtain ⟨u,hu⟩ := maxInd_support_nonempty hU a
  refine Finset.mem_biUnion.mpr ⟨anchorBlock G U u,
    Finset.mem_image.mpr ⟨u,(support_mem.mp hu).1,rfl⟩,?_⟩
  exact mem_block.mpr fun v hv=>support_related (tight_anchor_facts hT hU) hu hv

theorem block_disjoint (hT:Tight G) (hU:MaxInd G U) :
    ((blockFamily G U):Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hB
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hne (blocks_inter_eq hT hU hu hv ha hb)

theorem block_family_noedge (hT:Tight G) (hU:MaxInd G U)
    {A B:Finset V} (hA:A∈blockFamily G U) (hB:B∈blockFamily G U)
    (hne:A≠B) {a b:V} (ha:a∈A) (hb:b∈B) : ¬G.Adj a b := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hA
  have hnot : b∉anchorBlock G U u := fun h=>Finset.disjoint_left.mp
    (block_disjoint hT hU (Finset.mem_image.mpr ⟨u,hu,rfl⟩) hB hne) h hb
  exact block_noedge hT hU hu ha hnot

end Fajtlowicz
