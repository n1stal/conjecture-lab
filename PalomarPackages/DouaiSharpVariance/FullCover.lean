module
public import ChainCover
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.GDelta.Basic

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def chainMap (T:Finset (Finset (LV D))) : (↥T→ℝ)→ₗ[ℝ] RV D where
  toFun c := ∑ f:↥T,c f • castVec (bary f.val)
  map_add' c d := by simp [add_smul,sum_add_distrib]
  map_smul' a c := by
    change (∑ f:↥T,(a*c f) • castVec (bary f.val))=a • ∑ f:↥T,c f • castVec (bary f.val)
    rw [smul_sum]
    exact sum_congr rfl (fun f _=> (smul_smul a (c f) _).symm)

omit [Fintype D] [DecidableEq D] in
theorem chainMap_eq (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ) :
    chainMap T (fun f=>c f.val)=∑ f∈T,c f • castVec (bary f) := by
  change (∑ f:↥T,c f.val • castVec (bary f.val))=_
  exact sum_attach T (fun f=>c f • castVec (bary f))

omit [Fintype D] [DecidableEq D] in
theorem chainCone_image (T:Finset (Finset (LV D))) :
    chainCone T=chainMap T '' {c:↥T→ℝ|∀ f,0≤c f} := by
  classical
  ext x
  constructor
  · rintro ⟨c,hc,he⟩
    exact ⟨fun f=>c f.val,fun f=>hc f.val f.property,(chainMap_eq T c).trans he⟩
  · rintro ⟨c,hc,he⟩
    let d:Finset (LV D)→ℝ := fun f=>if h:f∈T then c ⟨f,h⟩ else 0
    have hd:∀ f∈T,0≤d f := by intro f hf;simpa [d,hf] using hc ⟨f,hf⟩
    refine ⟨d,hd,?_⟩
    rw [←chainMap_eq]
    have hdq:(fun f:↥T=>d f.val)=c := by funext f;simp [d,f.property]
    rw [hdq,he]

theorem GeneralFan.chainMap_injective (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈F.allChains) : Function.Injective (chainMap T) := by
  intro c d he
  funext f
  exact Fintype.linearIndependent_iffₛ.mp (F.chain_independent_of_mem hT) c d he f

theorem GeneralFan.chainCone_closed (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈F.allChains) : IsClosed (chainCone T) := by
  rw [chainCone_image]
  have hEmb:=LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (F.chainMap_injective hT))
  apply hEmb.isClosedMap
  have he:{c:↥T→ℝ|∀ f,0≤c f}=⋂ f:↥T,{c:↥T→ℝ|0≤c f} := by ext c;simp
  rw [he]
  exact isClosed_iInter (fun f=>isClosed_le continuous_const (continuous_apply f))

theorem GeneralFan.chain_card_le (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈F.allChains) : T.card≤Fintype.card D := by
  have hh := (F.chain_independent_of_mem hT).fintype_card_le_finrank
  simpa [Module.finrank_pi] using hh

theorem GeneralFan.small_chain_nowhere (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (_hT:T∈F.allChains) (hcard:T.card<Fintype.card D) :
    IsNowhereDense (chainCone T) := by
  let V := (chainMap T).range
  have hclosed:IsClosed (V:Set (RV D)) := V.isClosed_of_finiteDimensional
  have hproper:V≠⊤ := by
    intro he
    have hh:=LinearMap.finrank_range_le (chainMap T)
    change Module.finrank ℝ V≤Module.finrank ℝ (↥T→ℝ) at hh
    rw [he] at hh
    have htop : Module.finrank ℝ (↥(⊤:Submodule ℝ (RV D)))=Fintype.card D := by
      rw [←Module.finrank_pi ℝ (ι:=D)]
      exact LinearEquiv.finrank_eq Submodule.topEquiv
    rw [htop,Module.finrank_pi] at hh
    simp at hh
    omega
  have hnow:IsNowhereDense (V:Set (RV D)) := by
    apply hclosed.isNowhereDense_iff.mpr
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hn
    exact hproper (V.eq_top_of_nonempty_interior' hn)
  apply hnow.mono
  rw [chainCone_image]
  rintro x ⟨c,hc,rfl⟩
  exact ⟨c,rfl⟩

noncomputable def GeneralFan.fullChains (F:GeneralFan D) :
    Finset (Finset (Finset (LV D))) :=
  F.allChains.filter (fun T=>T.card=Fintype.card D)

/-- The full-dimensional parts alone cover every point, since a
nonempty open complement cannot lie in a finite union of proper
linear subspaces. -/
theorem GeneralFan.full_chain_cover (F:GeneralFan D) (x:RV D) :
    ∃ T∈F.fullChains,x∈chainCone T := by
  classical
  let B : Set (RV D) := ⋃ T∈F.fullChains,chainCone T
  let S := F.allChains.filter (fun T=>T.card<Fintype.card D)
  let A : Set (RV D) := ⋃ T∈S,chainCone T
  have hB:IsClosed B := by
    unfold B
    exact isClosed_biUnion_finset (fun T hT=>F.chainCone_closed (mem_filter.mp hT).1)
  have hA:IsNowhereDense A := by
    unfold A
    apply IsNowhereDense.biUnion
    intro T hT
    exact F.small_chain_nowhere (mem_filter.mp hT).1 (mem_filter.mp hT).2
  have hsub:Bᶜ⊆A := by
    intro y hy
    obtain ⟨T,hT,hyt⟩ := F.chain_cover y
    have hn:T.card≠Fintype.card D := by
      intro he
      apply hy
      simp only [B,Set.mem_iUnion]
      exact ⟨T,mem_filter.mpr ⟨hT,he⟩,hyt⟩
    have hcard := lt_of_le_of_ne (F.chain_card_le hT) hn
    simp only [A,Set.mem_iUnion]
    exact ⟨T,mem_filter.mpr ⟨hT,hcard⟩,hyt⟩
  have hcnow:=hA.mono hsub
  have hempty : Bᶜ=∅ := by
    have ho := hB.isOpen_compl
    unfold IsNowhereDense at hcnow
    have hmon := interior_mono (subset_closure : Bᶜ⊆closure Bᶜ)
    rw [ho.interior_eq,hcnow] at hmon
    exact Set.eq_empty_of_subset_empty hmon
  have hx:x∈B := by
    by_contra hn
    have hh:x∈Bᶜ := hn
    rw [hempty] at hh
    exact hh
  simpa [B,Set.mem_iUnion] using hx

#print axioms GeneralFan.full_chain_cover
end DouaiBarycentric


