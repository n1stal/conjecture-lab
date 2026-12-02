module
public import QCyclicReconstruction
@[expose] public section
namespace QMatroidConnectivity
open FulcherCoord Module Submodule Classical
noncomputable section
variable {F V:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V]

omit hD in
theorem outside_two (P Q:Submodule F V) (hp:P≠⊤) (hq:Q≠⊤) :
    ∃ v:V,v∉P ∧ v∉Q := by
  obtain ⟨x,hx⟩ : ∃ x:V,x∉P := by
    by_contra h; push Not at h; exact hp (eq_top_iff.mpr fun x _=>h x)
  obtain ⟨y,hy⟩ : ∃ y:V,y∉Q := by
    by_contra h; push Not at h; exact hq (eq_top_iff.mpr fun x _=>h x)
  by_cases hxQ:x∈Q
  · by_cases hyP:y∈P
    · refine ⟨x+y,?_,?_⟩
      · intro h; exact hx (by simpa using P.sub_mem h hyP)
      · intro h; exact hy (by simpa using Q.sub_mem h hxQ)
    · exact ⟨y,hyP,hy⟩
  · exact ⟨x,hx,hxQ⟩

theorem extend_indep_outside {r:Submodule F V→ℕ} (hr:QRank r) {A P:Submodule F V}
    (hA:QIndependent r A) (hsmall:dim A<r ⊤) ( _hAP:A≤P) (hp:P≠⊤) :
    ∃ B, A≤B ∧ QIndependent r B ∧ dim B=dim A+1 ∧ ∃ v:V,v∉P ∧ B=A⊔F∙v := by
  obtain ⟨C,hAC,hCR,hCF⟩:=closure_exists hr A
  have hc:C≠⊤:=by intro he; rw [he,hA] at hCR; omega
  obtain ⟨v,hvC,hvP⟩:=outside_two C P hc hp
  have hv0:v≠0:=fun he=>hvC (he ▸ C.zero_mem)
  let L:Submodule F V:=F∙v
  have hL:dim L=1:=finrank_span_singleton hv0
  have hLC:¬L≤C:=fun h=>hvC (h (mem_span_singleton_self v))
  have hLA:¬L≤A:=fun h=>hLC (h.trans hAC)
  have hinf:A⊓L=⊥:=by
    have hd:=finrank_mono (inf_le_right : A⊓L≤L)
    by_contra h
    have hp:0<dim (A⊓L):=by have hh:=Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h); simpa using hh
    have he:A⊓L=L:=eq_of_le_of_finrank_eq inf_le_right (by unfold dim at *; omega)
    exact hLA (he ▸ inf_le_left)
  have hd:=finrank_sup_add_finrank_inf_eq A L
  rw [hinf,finrank_bot,add_zero] at hd
  change dim (A⊔L)=dim A+dim L at hd
  rw [hL] at hd
  have hinc:=hCF L hL hLC
  have hsub:=hr.submodular C (A⊔L)
  have hs:C⊔(A⊔L)=C⊔L:=by rw [←sup_assoc,sup_eq_left.mpr hAC]
  have hm:=hr.monotone (show A≤C⊓(A⊔L) from le_inf hAC le_sup_left)
  rw [hs] at hsub
  have hbound:=hr.bounded (A⊔L)
  refine ⟨A⊔L,le_sup_left,?_,hd,v,hvP,rfl⟩
  unfold QIndependent at *
  omega

theorem gap_qrank (X:Submodule F V) : QRank (fun A=>gap A X) := by
  constructor
  · intro A; exact Nat.sub_le _ _
  · exact gap_mono X
  · intro A B; simpa only [add_comm] using gap_mixed A B X X le_rfl

theorem common_extend {r s:Submodule F V→ℕ} (hr:QRank r) (hs:QRank s)
    {A:Submodule F V} (hAr:QIndependent r A) (hAs:QIndependent s A)
    (hsmall:dim A<min (r ⊤) (s ⊤)) :
    ∃ B,A≤B ∧ QIndependent r B ∧ QIndependent s B ∧ dim B=dim A+1 := by
  obtain ⟨P,hAP,hPr,hPF⟩:=closure_exists hs A
  have hp:P≠⊤:=by intro he;rw [he,hAs] at hPr;omega
  obtain ⟨B,hAB,hBr,hBd,v,hvP,hB⟩:=extend_indep_outside hr hAr (by omega) hAP hp
  let L:Submodule F V:=F∙v
  have hv0:v≠0:=fun he=>hvP (he ▸ P.zero_mem)
  have hL:dim L=1:=finrank_span_singleton hv0
  have hLP:¬L≤P:=fun h=>hvP (h (mem_span_singleton_self v))
  have hinc:=hPF L hL hLP
  have hsub:=hs.submodular P (A⊔L)
  rw [←sup_assoc,sup_eq_left.mpr hAP] at hsub
  have hm:=hs.monotone (show A≤P⊓(A⊔L) from le_inf hAP le_sup_left)
  have hb:=hs.bounded B
  change B=A⊔L at hB
  rw [←hB] at hsub hm
  refine ⟨B,hAB,hBr,?_,hBd⟩
  unfold QIndependent at *
  omega

theorem common_independent {r s:Submodule F V→ℕ} (hr:QRank r) (hs:QRank s) (k:ℕ)
    (hk:k≤min (r ⊤) (s ⊤)) : ∃ B,QIndependent r B ∧ QIndependent s B ∧ dim B=k := by
  induction k with
  | zero =>
    have h1:=hr.bounded ⊥
    have h2:=hs.bounded ⊥
    rw [show dim (⊥:Submodule F V)=0 from finrank_bot F V] at h1 h2
    exact ⟨⊥,by unfold QIndependent;simpa using h1,by unfold QIndependent;simpa using h2,finrank_bot _ _⟩
  | succ k ih =>
    obtain ⟨A,hAr,hAs,hAd⟩:=ih (by unfold dim at *; omega)
    obtain ⟨B,_,hBr,hBs,hBd⟩:=common_extend hr hs hAr hAs (by unfold dim at *; omega)
    exact ⟨B,hBr,hBs,by omega⟩
#print axioms common_independent
end
end QMatroidConnectivity
