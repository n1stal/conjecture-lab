module
public import FajtSwapSupport
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

theorem private_ne_anchor (hU:MaxInd G U) {u w x:V} (hw:w∈U) (huw:u≠w)
    (hx:x∈privateClass G U u) : x≠w := by
  intro he; subst x
  have hh := support_anchor hU.1 hw
  rw [mem_private.mp hx] at hh
  exact huw (by simpa using hh)

theorem private_after_one (hU:MaxInd G U)
    {u w x:V} (hw:w∈U) (huw:u≠w) (hx:x∈privateClass G U u) :
    privateClass G ((U\{u})∪{x}) w =
      (privateClass G U w).filter (fun b=>¬G.Adj x b) ∪
      (sharedClass G U u w).filter (fun b=>¬G.Adj x b) := by
  have hwx:w∉({x}:Finset V) := by simpa using (private_ne_anchor hU hw huw hx).symm
  ext b
  simp only [mem_private,support_replace_private_iff _ _ hwx,sdiff_one_singleton huw,
    Finset.mem_union,Finset.mem_filter,mem_shared,Finset.mem_singleton]
  have hbx : (anchorSupport G U b={w}∨anchorSupport G U b={u,w})→b≠x := by
    intro h he
    subst b
    rw [mem_private.mp hx] at h
    rcases h with h|h
    · exact huw (by simpa using h)
    · have hh := congrArg Finset.card h
      simp [huw] at hh
  constructor
  · rintro ⟨h,hb⟩
    have hn:¬G.Adj x b := fun h=> (hb x rfl).2 (G.adj_symm h)
    exact h.elim (fun h=>Or.inl ⟨h,hn⟩) (fun h=>Or.inr ⟨h,hn⟩)
  · rintro (⟨h,hn⟩|⟨h,hn⟩)
    · exact ⟨Or.inl h,fun y he=>he.symm ▸ ⟨hbx (Or.inl h),fun h=>hn (G.adj_symm h)⟩⟩
    · exact ⟨Or.inr h,fun y he=>he.symm ▸ ⟨hbx (Or.inr h),fun h=>hn (G.adj_symm h)⟩⟩

theorem private_after_two (hT:Tight G) (hU:MaxInd G U)
    {u v w a x:V} (hu:u∈U) (hv:v∈U) (hw:w∈U)
    (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (ha:a∈sharedClass G U u v) (hx:x∈privateClass G U u) :
    privateClass G ((U\{u,v})∪{x,a}) w =
      (privateClass G U w).filter (fun b=>¬G.Adj x b) ∪
      (sharedClass G U u w).filter (fun b=>¬G.Adj x b ∧ ¬G.Adj a b) ∪
      (sharedClass G U v w).filter (fun b=>¬G.Adj a b) := by
  have hwx:w≠x := (private_ne_anchor hU hw huw hx).symm
  have hwa:w≠a := fun he=>shared_anchor_ne hU.1 huv ha (he ▸ hw)
  have hwon:w∉({x,a}:Finset V) := by simp [hwx,hwa]
  ext b
  rw [mem_private,support_replace_private_iff _ _ hwon,
    sdiff_two_singleton huv huw hvw ((tight_anchor_facts hT hU).support_le b)]
  simp only [Finset.mem_union,Finset.mem_filter,mem_private,mem_shared]
  have hbx : (anchorSupport G U b={w}∨anchorSupport G U b={u,w}∨
      anchorSupport G U b={v,w})→b≠x := by
    intro h he
    subst b
    rw [mem_private.mp hx] at h
    rcases h with h|h|h
    · exact huw (by simpa using h)
    · have hh := congrArg Finset.card h
      simp [huw] at hh
    · have hh := congrArg Finset.card h
      simp [hvw] at hh
  have hba : (anchorSupport G U b={w}∨anchorSupport G U b={u,w}∨
      anchorSupport G U b={v,w})→b≠a := by
    intro h he
    subst b
    rw [mem_shared.mp ha] at h
    rcases h with h|h|h
    · have hh := congrArg Finset.card h
      simp [huv] at hh
    · have hh : v∈({u,w}:Finset V) := by rw [←h]; simp
      simp [Ne.symm huv,hvw] at hh
    · have hh : u∈({v,w}:Finset V) := by rw [←h]; simp
      simp [huv,huw] at hh
  have hnw : anchorSupport G U b={w}→¬G.Adj a b := fun he=>
    private_shared_noedge hT hU hw hu hv huw.symm hvw.symm huv (mem_private.mpr he) ha
  have hnv : anchorSupport G U b={v,w}→¬G.Adj x b := fun he=>
    fun hh=>private_shared_noedge hT hU hu hv hw huv huw hvw hx (mem_shared.mpr he) (G.adj_symm hh)
  constructor
  · rintro ⟨h,hb⟩
    have hnx : ¬G.Adj x b := fun hh=>(hb x (by simp)).2 (G.adj_symm hh)
    have hna : ¬G.Adj a b := fun hh=>(hb a (by simp)).2 (G.adj_symm hh)
    rcases h with h|h|h
    · exact Or.inl (Or.inl ⟨h,hnx⟩)
    · exact Or.inl (Or.inr ⟨h,hnx,hna⟩)
    · exact Or.inr ⟨h,hna⟩
  · intro h
    have hh : (anchorSupport G U b={w}∨anchorSupport G U b={u,w}∨anchorSupport G U b={v,w})
        ∧ ¬G.Adj x b ∧ ¬G.Adj a b := by
      rcases h with ((⟨h,hn⟩|⟨h,hnx,hna⟩)|⟨h,hna⟩)
      · exact ⟨Or.inl h,hn,hnw h⟩
      · exact ⟨Or.inr (Or.inl h),hnx,hna⟩
      · exact ⟨Or.inr (Or.inr h),hnv h,hna⟩
    refine ⟨hh.1,?_⟩
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact ⟨hbx hh.1,fun h=>hh.2.1 (G.adj_symm h)⟩
    · exact ⟨hba hh.1,fun h=>hh.2.2 (G.adj_symm h)⟩

end Fajtlowicz
