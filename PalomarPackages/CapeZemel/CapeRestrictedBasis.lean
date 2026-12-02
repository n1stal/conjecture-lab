module
public import CapeBasis
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {α:Type*} [DecidableEq α] [LinearOrder α]
set_option linter.unusedSectionVars false

namespace BracketMatching
lemma selected_weight_lt_left {S:Finset α} (M:BracketMatching S) (B:Finset α) (h:M.selected B)
    (w:α→ℕ) (hw:StrictMono w) (hne:B≠M.lefts) :
    (∑ x∈M.lefts,w x)<(∑ x∈B,w x) := by
  have hex:∃ p∈M.arcs,p.1∉B:=by
    by_contra hh
    push Not at hh
    apply hne
    rw [←M.selected_image B h]
    exact image_congr (fun p hp=>ite_eq_left (hh p hp))
  obtain ⟨p,hp,hpB⟩:=hex
  rw [←M.selected_image B h,sum_image (M.chooseEnd_injective B),lefts,sum_image]
  · apply sum_lt_sum
    · exact fun q hq=>hw.monotone (M.left_le_chooseEnd B q hq)
    · exact ⟨p,hp,by rw [chooseEnd,ite_eq_right hpB]; exact hw (M.ordered p hp)⟩
  · intro p hp q hq he
    by_contra hne
    exact (M.disjoint p hp q hq hne).1 he
end BracketMatching

def prefixLE (A B:Finset α) : Prop := ∀ t:α,(A.filter (·≤t)).card≤(B.filter (·≤t)).card

def Supported {S:Finset α} {r:ℕ} (P:Finset α→Prop) :
    Submodule ℚ (Layer S r→ℚ) where
  carrier := {f | ∀ B:Layer S r, ¬P B.val → f B=0}
  zero_mem' := by intro B _; rfl
  add_mem' := by intro f g hf hg B hB; change f B+g B=0; rw [hf B hB,hg B hB,add_zero]
  smul_mem' := by intro c f hf B hB; change c*f B=0; rw [hf B hB,mul_zero]

abbrev AdmissibleMatch (S:Finset α) (r:ℕ) (lo hi:Finset α→Prop) :=
    {M:MatchingLayer S r // lo M.val.rights ∧ hi M.val.lefts}

instance (S:Finset α) (r:ℕ) (lo hi:Finset α→Prop) : Fintype (AdmissibleMatch S r lo hi) := by
  classical
  unfold AdmissibleMatch
  infer_instance

def restrictedVec {S:Finset α} {r:ℕ} {lo hi:Finset α→Prop}
    (M:AdmissibleMatch S r lo hi) : Layer S r→ℚ := matchingVec M.val

theorem bad_right_coefficient {S:Finset α} {r:ℕ}
    (lo:Finset α→Prop) (hlo:∀ A B, prefixLE A B→lo A→lo B)
    (w:α→ℕ) (hw:StrictMono w)
    (g:MatchingLayer S r→ℚ) (f:Layer S r→ℚ)
    (hfg:∑ M,g M • matchingVec M=f)
    (hf:f∈Supported lo) :
    ∀ M, ¬lo M.val.rights → g M=0 := by
  classical
  intro i hi
  by_contra hgi
  let U:Finset (MatchingLayer S r):=univ.filter (fun M=>g M≠0 ∧ ¬lo M.val.rights)
  let W:MatchingLayer S r→ℕ:=fun M=>∑ x∈M.val.rights,w x
  have hU:U.Nonempty:=⟨i,mem_filter.mpr ⟨mem_univ _,hgi,hi⟩⟩
  obtain ⟨M,hM,hmax⟩:=exists_max_image U W hU
  let B:=rightsLayer M
  have hbad:¬lo B.val:=(mem_filter.mp hM).2.2
  let proj : (Layer S r→ℚ)→ₗ[ℚ]ℚ := LinearMap.proj B
  have h:=congrArg proj hfg
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  change (∑ N:MatchingLayer S r,g N*matchingVec N B)=f B at h
  rw [hf B hbad] at h
  have hdiag: (∑ N:MatchingLayer S r,g N*matchingVec N B)=g M:=by
    rw [sum_eq_single M]
    · change g M*M.val.harmonicVec (rightsLayer M)=g M
      rw [rightsLayer,M.val.harmonicVec_at_rights M.property,mul_one]
    · intro N _ hNM
      by_cases hgN:g N=0
      · rw [hgN,zero_mul]
      · have hz:matchingVec N B=0:=by
          by_contra hNz
          have hsel: N.val.selected M.val.rights :=
            (N.val.harmonicVec_nonzero_iff B).mp hNz
          have hneq:M.val.rights≠N.val.rights:=fun he=>hNM (Subtype.ext (N.val.rights_injective M.val he.symm))
          have hNbad:¬lo N.val.rights:=fun hh=>hbad (hlo _ _ (fun t=>(N.val.selected_between _ hsel t).1) hh)
          have hNU:N∈U:=mem_filter.mpr ⟨mem_univ _,hgN,hNbad⟩
          have hle:=hmax N hNU
          have hlt:=N.val.selected_weight_lt_right M.val.rights hsel w hw hneq
          change W M<W N at hlt
          omega
        rw [hz,mul_zero]
    · simp
  rw [hdiag] at h
  exact (mem_filter.mp hM).2.1 h

theorem bad_left_coefficient {S:Finset α} {r:ℕ}
    (hi:Finset α→Prop) (hhi:∀ A B, prefixLE A B→hi B→hi A)
    (w:α→ℕ) (hw:StrictMono w)
    (g:MatchingLayer S r→ℚ) (f:Layer S r→ℚ)
    (hfg:∑ M,g M • matchingVec M=f)
    (hf:f∈Supported hi) :
    ∀ M, ¬hi M.val.lefts → g M=0 := by
  classical
  intro i hi'
  by_contra hgi
  let U:Finset (MatchingLayer S r):=univ.filter (fun M=>g M≠0 ∧ ¬hi M.val.lefts)
  let W:MatchingLayer S r→ℕ:=fun M=>∑ x∈M.val.lefts,w x
  have hU:U.Nonempty:=⟨i,mem_filter.mpr ⟨mem_univ _,hgi,hi'⟩⟩
  obtain ⟨M,hM,hmin⟩:=exists_min_image U W hU
  let B:=leftsLayer M
  have hbad:¬hi B.val:=(mem_filter.mp hM).2.2
  let proj : (Layer S r→ℚ)→ₗ[ℚ]ℚ := LinearMap.proj B
  have h:=congrArg proj hfg
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  change (∑ N:MatchingLayer S r,g N*matchingVec N B)=f B at h
  rw [hf B hbad] at h
  have hdiag: (∑ N:MatchingLayer S r,g N*matchingVec N B)=g M*(-1:ℚ)^r:=by
    rw [sum_eq_single M]
    · change g M*M.val.harmonicVec (leftsLayer M)=_
      rw [leftsLayer,M.val.harmonicVec_at_lefts M.property]
    · intro N _ hNM
      by_cases hgN:g N=0
      · rw [hgN,zero_mul]
      · have hz:matchingVec N B=0:=by
          by_contra hNz
          have hsel: N.val.selected M.val.lefts :=
            (N.val.harmonicVec_nonzero_iff B).mp hNz
          have hneq:M.val.lefts≠N.val.lefts:=fun he=>hNM (Subtype.ext (N.val.lefts_injective M.val he.symm))
          have hNbad:¬hi N.val.lefts:=fun hh=>hbad (hhi _ _ (fun t=>(N.val.selected_between _ hsel t).2) hh)
          have hNU:N∈U:=mem_filter.mpr ⟨mem_univ _,hgN,hNbad⟩
          have hle:=hmin N hNU
          have hlt:=N.val.selected_weight_lt_left M.val.lefts hsel w hw hneq
          change W N<W M at hlt
          omega
        rw [hz,mul_zero]
    · simp
  rw [hdiag] at h
  have hg0:g M=0:=(mul_eq_zero.mp h).resolve_right (by positivity)
  exact (mem_filter.mp hM).2.1 hg0

theorem restricted_span (S:Finset α) (r:ℕ)
    (lo hi:Finset α→Prop) (hlo:∀ A B,prefixLE A B→lo A→lo B)
    (hhi:∀ A B,prefixLE A B→hi B→hi A)
    (w:α→ℕ) (hw:StrictMono w) (hn:2*r≤S.card) :
    Submodule.span ℚ (Set.range (restrictedVec (S:=S) (r:=r) (lo:=lo) (hi:=hi))) =
      Harmonic S r ⊓ (Supported lo ⊓ Supported hi) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨M,rfl⟩
    refine ⟨M.val.val.harmonicVec_mem M.val.property,?_,?_⟩
    · intro B hB
      by_contra hz
      have hsel: M.val.val.selected B.val:=(M.val.val.harmonicVec_nonzero_iff B).mp hz
      exact hB (hlo _ _ (fun t=>(M.val.val.selected_between _ hsel t).1) M.property.1)
    · intro B hB
      by_contra hz
      have hsel: M.val.val.selected B.val:=(M.val.val.harmonicVec_nonzero_iff B).mp hz
      exact hB (hhi _ _ (fun t=>(M.val.val.selected_between _ hsel t).2) M.property.2)
  · intro f hf
    have hmem:f∈Submodule.span ℚ (Set.range (matchingVec (S:=S) (r:=r))):=by rw [matchingVec_span S r w hw hn]; exact hf.1
    obtain ⟨g,hfg⟩:=(Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    have hR:=bad_right_coefficient lo hlo w hw g f hfg hf.2.1
    have hL:=bad_left_coefficient hi hhi w hw g f hfg hf.2.2
    rw [←hfg]
    apply Submodule.sum_mem
    intro M _
    by_cases hM:lo M.val.rights ∧ hi M.val.lefts
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨⟨M,hM⟩,rfl⟩
    · have hz:g M=0:=by
        by_cases h1:lo M.val.rights
        · exact hL M (fun h2=>hM ⟨h1,h2⟩)
        · exact hR M h1
      rw [hz,zero_smul]
      exact Submodule.zero_mem _

theorem restricted_finrank (S:Finset α) (r:ℕ)
    (lo hi:Finset α→Prop) (hlo:∀ A B,prefixLE A B→lo A→lo B)
    (hhi:∀ A B,prefixLE A B→hi B→hi A)
    (w:α→ℕ) (hw:StrictMono w) (hn:2*r≤S.card) :
    Module.finrank ℚ ↥(Harmonic S r ⊓ (Supported lo ⊓ Supported hi)) =
      Fintype.card (AdmissibleMatch S r lo hi) := by
  rw [←restricted_span S r lo hi hlo hhi w hw hn]
  apply finrank_span_eq_card
  exact (matchingVec_independent S r w hw).comp Subtype.val Subtype.val_injective

#print axioms restricted_finrank
end
end CapeZemel
