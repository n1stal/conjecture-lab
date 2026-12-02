module
public import BarNullity
@[expose] public section
namespace QMatroidConnectivity
open FulcherCoord Module Submodule Classical
noncomputable section
variable {F V I:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V] [hI:Fintype I] [hDec:DecidableEq I]

def avoidIntersection (X:I→Submodule F V) (J:Finset I) : Submodule F V := J.inf X
def QHall (X:I→Submodule F V) (T:Submodule F V) : Prop :=
  ∀ J:Finset I,dim (T⊓avoidIntersection X J)+J.card≤Fintype.card I

omit hD hI hDec in
theorem avoidIntersection_anti (X:I→Submodule F V) {J K:Finset I} (h:J⊆K) :
    avoidIntersection X K≤avoidIntersection X J := by
  unfold avoidIntersection
  apply Finset.le_inf
  intro i hi
  exact Finset.inf_le (h hi)

omit hD hI in
theorem avoidIntersection_union (X:I→Submodule F V) (J K:Finset I) :
    avoidIntersection X (J∪K)=avoidIntersection X J⊓avoidIntersection X K := Finset.inf_union

theorem tight_inter (X:I→Submodule F V) {T:Submodule F V} (hT:QHall X T)
    {J K:Finset I} (hJ:dim (T⊓avoidIntersection X J)+J.card=Fintype.card I)
    (hK:dim (T⊓avoidIntersection X K)+K.card=Fintype.card I) :
    dim (T⊓avoidIntersection X (J∩K))+(J∩K).card=Fintype.card I := by
  let A:=T⊓avoidIntersection X J
  let B:=T⊓avoidIntersection X K
  have hsup:A⊔B≤T⊓avoidIntersection X (J∩K):=
    sup_le (inf_le_inf_left T (avoidIntersection_anti X Finset.inter_subset_left))
      (inf_le_inf_left T (avoidIntersection_anti X Finset.inter_subset_right))
  have hinf:A⊓B=T⊓avoidIntersection X (J∪K):=by
    simp only [A,B,avoidIntersection_union]
    ac_rfl
  have hdim:=finrank_sup_add_finrank_inf_eq A B
  rw [hinf] at hdim
  have hmon:=finrank_mono hsup
  have hcard:=Finset.card_union_add_card_inter J K
  have h1:=hT (J∩K)
  have h2:=hT (J∪K)
  change dim A+J.card=Fintype.card I at hJ
  change dim B+K.card=Fintype.card I at hK
  unfold dim at *
  omega

theorem exists_bad_hyperplane (X:I→Submodule F V) {T:Submodule F V} (hT:QHall X T)
    (hsmall:dim T<Fintype.card I)
    (hglobal:∀ J:Finset I,dim (avoidIntersection X J)+J.card≤finrank F V) :
    ∃ P:Submodule F V,T≤P ∧ P≠⊤ ∧
      ∀ J:Finset I,dim (T⊓avoidIntersection X J)+J.card=Fintype.card I →
        T⊔avoidIntersection X J≤P := by
  by_cases ht:∃ J:Finset I,dim (T⊓avoidIntersection X J)+J.card=Fintype.card I
  · let P:ℕ→Prop:=fun n=>∃ J:Finset I,
      dim (T⊓avoidIntersection X J)+J.card=Fintype.card I ∧ J.card=n
    have hex:∃n,P n:=by obtain ⟨J,hJ⟩:=ht;exact ⟨_,J,hJ,rfl⟩
    obtain ⟨J,hJ,hcardJ⟩:=Nat.find_spec hex
    have hmin:∀ K:Finset I,dim (T⊓avoidIntersection X K)+K.card=Fintype.card I → J⊆K:=by
      intro K hK
      have h:=tight_inter X hT hJ hK
      have hle:=Nat.find_min' hex (show P (J∩K).card from ⟨J∩K,h,rfl⟩)
      have hcard: J.card≤(J∩K).card:=by omega
      have he:J∩K=J:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard
      exact he ▸ Finset.inter_subset_right
    have hd:=finrank_sup_add_finrank_inf_eq T (avoidIntersection X J)
    have hgl:=hglobal J
    refine ⟨T⊔avoidIntersection X J,le_sup_left,?_,?_⟩
    · intro he
      rw [he,finrank_top] at hd
      unfold dim at *
      omega
    · intro K hK
      exact sup_le_sup_left (avoidIntersection_anti X (hmin K hK)) T
  · refine ⟨T,le_rfl,?_,?_⟩
    · intro he
      have hb:=hglobal ∅
      simp [avoidIntersection] at hb
      have htop:=hglobal Finset.univ
      rw [he] at hsmall
      have hd:dim (⊤:Submodule F V)=finrank F V:=finrank_top _ _
      rw [hd] at hsmall
      simp at htop
      omega
    · intro J hJ
      exact False.elim (ht ⟨J,hJ⟩)

theorem line_increment_le (T:Submodule F V) (v:V) : dim (T⊔F∙v)≤dim T+1 := by
  have hd:=finrank_sup_add_finrank_inf_eq T (F∙v)
  have hl:dim (F∙v)≤1:=by
    by_cases h:v=0
    · rw [h,Submodule.span_zero_singleton]; unfold dim; rw [finrank_bot]; exact Nat.zero_le _
    · exact le_of_eq (finrank_span_singleton h)
  unfold dim at *
  omega

theorem inf_line_increment_le (T S:Submodule F V) (v:V) :
    dim ((T⊔F∙v)⊓S)≤dim (T⊓S)+1 := by
  have h1:=finrank_sup_add_finrank_inf_eq (T⊔F∙v) S
  have h2:=finrank_sup_add_finrank_inf_eq T S
  have h3:=finrank_mono (sup_le_sup_right (show T≤T⊔F∙v from le_sup_left) S)
  have h4:=line_increment_le T v
  unfold dim at *
  omega

theorem inf_line_eq_of_outside (T S:Submodule F V) (v:V) (hv:v∉T⊔S) :
    dim ((T⊔F∙v)⊓S)=dim (T⊓S) := by
  have hne:v≠0:=fun h=>hv (h ▸ (T⊔S).zero_mem)
  let L:Submodule F V:=F∙v
  have hL:dim L=1:=finrank_span_singleton hne
  have hinf:(T⊔S)⊓L=⊥:=by
    by_contra h
    have hh:=finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
    have hd:dim ((T⊔S)⊓L)≤dim L:=finrank_mono inf_le_right
    have he: (T⊔S)⊓L=L:=eq_of_le_of_finrank_eq inf_le_right (by unfold dim at *;simp at hh;omega)
    have hvL:v∈L:=mem_span_singleton_self v
    rw [←he] at hvL
    exact hv hvL.1
  have h1:=finrank_sup_add_finrank_inf_eq (T⊔S) L
  rw [hinf,finrank_bot,add_zero] at h1
  have h2:=finrank_sup_add_finrank_inf_eq (T⊔L) S
  have he:(T⊔L)⊔S=(T⊔S)⊔L:=by ac_rfl
  rw [he] at h2
  have h3:=finrank_sup_add_finrank_inf_eq T S
  have hd:=line_increment_le T v
  have hm:=finrank_mono (inf_le_inf_right S (show T≤T⊔L from le_sup_left))
  unfold dim at *
  change finrank F ↥(T⊔L)≤finrank F T+1 at hd
  change finrank F ↥((T⊔L)⊓S)=finrank F ↥(T⊓S)
  omega

theorem qhall_extend {r:Submodule F V→ℕ}(hr:QRank r) (X:I→Submodule F V)
    {T:Submodule F V}(hT:QHall X T)(hi:QIndependent r T)
    (hsmall:dim T<Fintype.card I)(hrank:Fintype.card I≤r ⊤)
    (hglobal:∀ J:Finset I,dim (avoidIntersection X J)+J.card≤finrank F V) :
    ∃ B,QHall X B ∧ QIndependent r B ∧ dim B=dim T+1 := by
  obtain ⟨P,hTP,hP,hbad⟩:=exists_bad_hyperplane X hT hsmall hglobal
  obtain ⟨B,_,hB,hBd,v,hv,hBV⟩:=extend_indep_outside hr hi (by omega) hTP hP
  refine ⟨B,?_,hB,hBd⟩
  intro J
  have h:=hT J
  by_cases ht:dim (T⊓avoidIntersection X J)+J.card=Fintype.card I
  · have hv':v∉T⊔avoidIntersection X J:=fun hh=>hv (hbad J ht hh)
    rw [hBV,inf_line_eq_of_outside T _ v hv',ht]
  · have hn:=inf_line_increment_le T (avoidIntersection X J) v
    rw [hBV]
    omega

theorem qhall_full {r:Submodule F V→ℕ}(hr:QRank r) (X:I→Submodule F V)
    (hrank:Fintype.card I≤r ⊤)
    (hglobal:∀ J:Finset I,dim (avoidIntersection X J)+J.card≤finrank F V) :
    ∃ B,QHall X B ∧ QIndependent r B ∧ dim B=Fintype.card I := by
  let P:ℕ→Prop:=fun n=>∃ B,QHall X B ∧ QIndependent r B ∧ dim B=n
  have hP:∀n≤Fintype.card I,P n:=by
    intro n hn
    induction n with
    | zero =>
      refine ⟨⊥,?_,?_,finrank_bot _ _⟩
      · intro J; rw [bot_inf_eq]; unfold dim; rw [finrank_bot,zero_add]; exact Finset.card_le_univ J
      · unfold QIndependent
        have hh:=hr.bounded ⊥
        have hd:dim (⊥:Submodule F V)=0:=finrank_bot _ _
        omega
    | succ n ih =>
      obtain ⟨A,hA,hAr,hAd⟩:=ih (by omega)
      obtain ⟨B,hB,hBr,hBd⟩:=qhall_extend hr X hA hAr (by omega) hrank hglobal
      exact ⟨B,hB,hBr,by omega⟩
  exact hP _ le_rfl
#print axioms qhall_full
end
end QMatroidConnectivity
