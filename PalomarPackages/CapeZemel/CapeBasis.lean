module
public import CapeVectors
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {α:Type*} [DecidableEq α] [LinearOrder α]
set_option linter.unusedSectionVars false

abbrev MatchingLayer (S:Finset α) (r:ℕ) := {M:BracketMatching S // M.arcs.card=r}

def rightsLayer {S:Finset α} {r:ℕ} (M:MatchingLayer S r) : Layer S r :=
  mkLayer M.val.rights_sub (M.val.rights_card.trans M.property)
def leftsLayer {S:Finset α} {r:ℕ} (M:MatchingLayer S r) : Layer S r :=
  mkLayer M.val.lefts_sub (M.val.lefts_card.trans M.property)

def ballotEquiv (S:Finset α) (r:ℕ) : MatchingLayer S r ≃ ↥((S.powersetCard r).filter (Ballot S)) := by
  classical
  let f : MatchingLayer S r→↥((S.powersetCard r).filter (Ballot S)) := fun M=>
    ⟨M.val.rights,mem_filter.mpr ⟨(rightsLayer M).property,M.val.rights_ballot⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro M N h
    apply Subtype.ext
    exact M.val.rights_injective N.val (congrArg Subtype.val h)
  · intro B
    have hb:=mem_filter.mp B.property
    have hc:=mem_powersetCard.mp hb.1
    obtain ⟨M,hM⟩:=BracketMatching.exists_rights S B.val hc.1 hb.2
    have hm:M.arcs.card=r:=by rw [←M.rights_card,hM,hc.2]
    exact ⟨⟨M,hm⟩,Subtype.ext hM⟩

instance (S:Finset α) (r:ℕ) : Fintype (MatchingLayer S r) :=
  Fintype.ofEquiv _ (ballotEquiv S r).symm

theorem matching_card (S:Finset α) (r:ℕ) (hn:2*r≤S.card) :
    Fintype.card (MatchingLayer S r)=Module.finrank ℚ (Harmonic S r) := by
  rw [Fintype.card_congr (ballotEquiv S r),Fintype.card_coe,ballotCount S r hn]

def matchingVec {S:Finset α} {r:ℕ} (M:MatchingLayer S r) : Layer S r→ℚ := M.val.harmonicVec

theorem matchingVec_independent (S:Finset α) (r:ℕ) (w:α→ℕ) (hw:StrictMono w) :
    LinearIndependent ℚ (matchingVec (S:=S) (r:=r)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra hne
  let U:Finset (MatchingLayer S r):=univ.filter (fun M=>g M≠0)
  let W:MatchingLayer S r→ℕ:=fun M=>∑ x∈M.val.rights,w x
  have hU:U.Nonempty:=⟨i,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
  obtain ⟨M,hM,hmax⟩:=exists_max_image U W hU
  let B:=rightsLayer M
  let proj : (Layer S r→ℚ)→ₗ[ℚ]ℚ := LinearMap.proj B
  have h:=congrArg proj hg
  rw [map_sum,map_zero] at h
  simp only [map_smul,smul_eq_mul] at h
  change (∑ N:MatchingLayer S r,g N*matchingVec N B)=0 at h
  have hdiag: (∑ N:MatchingLayer S r,g N*matchingVec N B)=g M:=by
    rw [sum_eq_single M]
    · change g M*M.val.harmonicVec (rightsLayer M)=g M
      rw [rightsLayer,M.val.harmonicVec_at_rights M.property,mul_one]
    · intro N _ hNM
      by_cases hgN:g N=0
      · rw [hgN,zero_mul]
      · have hNU:N∈U:=mem_filter.mpr ⟨mem_univ _,hgN⟩
        have hle:=hmax N hNU
        have hz:matchingVec N B=0:=by
          by_contra hNz
          have hsel: N.val.selected M.val.rights :=
            (N.val.harmonicVec_nonzero_iff B).mp hNz
          have hneq:M.val.rights≠N.val.rights:=fun he=>hNM (Subtype.ext (N.val.rights_injective M.val he.symm))
          have hlt:=N.val.selected_weight_lt_right M.val.rights hsel w hw hneq
          change W M<W N at hlt
          omega
        rw [hz,mul_zero]
    · simp
  rw [hdiag] at h
  exact (mem_filter.mp hM).2 h

theorem matchingVec_span (S:Finset α) (r:ℕ) (w:α→ℕ) (hw:StrictMono w) (hn:2*r≤S.card) :
    Submodule.span ℚ (Set.range (matchingVec (S:=S) (r:=r)))=Harmonic S r := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨M,rfl⟩
    exact M.val.harmonicVec_mem M.property
  · rw [finrank_span_eq_card (matchingVec_independent S r w hw),matching_card S r hn]

theorem matchingVec_basis (n:ℕ) (S:Finset (Fin n)) (r:ℕ) (hn:2*r≤S.card) :
    LinearIndependent ℚ (matchingVec (S:=S) (r:=r)) ∧
      Submodule.span ℚ (Set.range (matchingVec (S:=S) (r:=r)))=Harmonic S r :=
  ⟨matchingVec_independent S r Fin.val (fun _ _ h=>h),
   matchingVec_span S r Fin.val (fun _ _ h=>h) hn⟩

#print axioms matchingVec_basis
end
end CapeZemel
