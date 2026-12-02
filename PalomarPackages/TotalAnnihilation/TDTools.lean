module
public import TDModel

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

theorem nbr_subset {S : Finset V} {E : Finset (V×V)} (u : V) : nbr S E u ⊆ S := filter_subset _ _

theorem nbr_self_not {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E) (u:V):u∉nbr S E u :=
  fun hu=>(adj_mem h ((nbr_mem h u u).1 hu)).2.2 rfl

theorem edgeOf_symm (u v:V):edgeOf u v=edgeOf v u:=by simp[edgeOf,min_comm,max_comm]

theorem edgeOf_ne {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E) {u v w:V}
    (hv:Adj E u v)(_hw:Adj E u w)(hEq:edgeOf u v=edgeOf u w):v=w :=by
  have h₁: v=(edgeOf u v).1∨v=(edgeOf u v).2:=by
    rcases le_total u v with hle|hle <;> simp[edgeOf,min_eq_left,min_eq_right,max_eq_left,max_eq_right,hle]
  have h₂:(edgeOf u w).1=u∨(edgeOf u w).1=w:=by
    rcases le_total u w with hle|hle <;> simp[edgeOf,min_eq_left,min_eq_right,hle]
  have h₃:(edgeOf u w).2=u∨(edgeOf u w).2=w:=by
    rcases le_total u w with hle|hle <;> simp[edgeOf,max_eq_left,max_eq_right,hle]
  rw[hEq] at h₁
  rcases h₁ with h₁|h₁
  · rcases h₂ with h₂|h₂
    · exact False.elim ((adj_mem h hv).2.2 (h₁.trans h₂).symm)
    · exact h₁.trans h₂
  · rcases h₃ with h₃|h₃
    · exact False.elim ((adj_mem h hv).2.2 (h₁.trans h₃).symm)
    · exact h₁.trans h₃

theorem nbr_image_eq {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E) (u:V):
    (nbr S E u).image (edgeOf u) = E.filter (fun e=>u=e.1∨u=e.2) :=by
  ext e
  constructor
  · intro he
    obtain ⟨v,hv,rfl⟩:=mem_image.mp he
    have hadj:Adj E u v:=(nbr_mem h _ _).1 hv
    apply mem_filter.mpr
    refine ⟨(adj_iff_edge h _ _).1 hadj,?_⟩
    rcases le_total u v with hle|hle <;> simp[edgeOf,min_eq_left,min_eq_right,max_eq_left,max_eq_right,hle]
  · intro he
    obtain ⟨he,hue⟩:=mem_filter.mp he
    rcases e with ⟨a,b⟩
    have hab:= (h _ he).2.2
    simp only[Prod.fst,Prod.snd] at hue hab
    rcases hue with rfl|rfl
    · exact mem_image.mpr ⟨b,(nbr_mem h _ _).2 (Or.inl he),by simp[edgeOf,min_eq_left hab.le,max_eq_right hab.le]⟩
    · exact mem_image.mpr ⟨a,(nbr_mem h _ _).2 (Or.inr he),by simp[edgeOf,min_eq_right hab.le,max_eq_left hab.le]⟩

theorem deg_incident {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E) (u:V):
    deg S E u=(E.filter (fun e=>u=e.1∨u=e.2)).card :=by
  rw[←nbr_image_eq h u]
  unfold deg
  symm
  apply card_image_of_injOn
  intro v hv w hw he
  exact edgeOf_ne h ((nbr_mem h _ _).1 hv) ((nbr_mem h _ _).1 hw) he

theorem degree_sum {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E):
    ∑ v∈S,deg S E v=2*E.card :=by
  classical
  simp_rw [deg_incident h,card_eq_sum_ones, sum_filter]
  rw [Finset.sum_comm]
  have hs(e:V×V)(he:e∈E):
      ∑ v∈S, (if v=e.1∨v=e.2 then (1:ℕ) else 0)=2 :=by
    have hh:=h _ he
    have hEq:S.filter (fun v=>v=e.1∨v=e.2)={e.1,e.2}:=by
      ext v
      simp only[mem_filter,mem_insert,mem_singleton]
      exact ⟨And.right,fun hv=>⟨hv.elim (fun he=>he.symm ▸ hh.1) (fun he=>he.symm ▸ hh.2.1),hv⟩⟩
    rw [←sum_filter,hEq]
    simp[ne_of_lt hh.2.2]
  rw [sum_congr rfl hs]
  simp [mul_comm]

theorem erase_valid {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E) (e:V×V):
    GraphValid S (E.erase e) :=fun _ he=>h _ (mem_of_mem_erase he)

theorem erase_degree {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E) {e:V×V}(he:e∈E)(v:V):
    (deg S (E.erase e) v:ℤ)= (deg S E v:ℤ) - if v=e.1∨v=e.2 then 1 else 0 :=by
  rw[deg_incident (erase_valid h e),deg_incident h]
  rw [filter_erase]
  by_cases hv:v=e.1∨v=e.2
  · have hm:e∈E.filter (fun x=>v=x.1∨v=x.2):=mem_filter.mpr ⟨he,hv⟩
    rw[ite_eq_left hv,card_erase_of_mem hm]
    have hp:=card_pos.mpr ⟨e,hm⟩
    omega
  · have hm:e∉E.filter (fun x=>v=x.1∨v=x.2):=fun he=>hv (mem_filter.mp he).2
    rw[ite_eq_right hv,erase_eq_of_notMem hm]
    omega

theorem erase_adj_iff {S : Finset V} {E : Finset (V×V)} (h:GraphValid S E) {e:V×V}(u v:V):
    Adj (E.erase e) u v ↔ Adj E u v ∧ edgeOf u v≠e :=by
  rw[adj_iff_edge (erase_valid h e),adj_iff_edge h,mem_erase]
  tauto

theorem nbr_restrict {T : Finset V} {E : Finset (V×V)} (u:V)(hu:u∈T):
    nbr T (restrictEdges E T) u=T.filter (Adj E u) :=by
  ext v
  simp only[nbr,mem_filter,restrict_adj]
  tauto

theorem td_union {S T : Finset V} {E F : Finset (V×V)} {D H : Finset V}
    (hD:TD S E D)(hH:TD T F H):
    TD (S∪T) (E∪F) (D∪H) :=by
  refine ⟨union_subset_union hD.1 hH.1,?_⟩
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨u,hu,hadj⟩:=hD.2 v hv
    exact ⟨u,mem_union_left _ hu,hadj.imp (fun he=>mem_union_left _ he) (fun he=>mem_union_left _ he)⟩
  · obtain ⟨u,hu,hadj⟩:=hH.2 v hv
    exact ⟨u,mem_union_right _ hu,hadj.imp (fun he=>mem_union_right _ he) (fun he=>mem_union_right _ he)⟩

end TotalAnnihilation
