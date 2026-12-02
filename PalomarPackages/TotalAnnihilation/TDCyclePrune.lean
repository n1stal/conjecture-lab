module
public import TDCycleBuild

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V:Type*} [LinearOrder V]

def Removable (S:Finset V)(E P:Finset (V×V))(u v:V):Prop:=
  edgeOf u v∈E ∧ edgeOf u v∉P ∧ Connected S (E.erase (edgeOf u v))

theorem removable_symm {S:Finset V}{E P:Finset (V×V)}{u v:V}(h:Removable S E P u v):
    Removable S E P v u:=by simpa only[Removable,edgeOf_symm v u] using h

theorem removable_deg {S:Finset V}{E P:Finset (V×V)}(hG:GraphValid S E)(hn:2≤S.card){u v:V}
    (h:Removable S E P u v):2≤deg S E u∧2≤deg S E v:=by
  have ha:Adj E u v:=(adj_iff_edge hG _ _).2 h.1
  have hm:=adj_mem hG ha
  have hu:=connected_min (erase_valid hG _) h.2.2 hn u hm.1
  have hv:=connected_min (erase_valid hG _) h.2.2 hn v hm.2.1
  have he1:=erase_degree hG h.1 u
  have he2:=erase_degree hG h.1 v
  rcases (edgeOf_endpoints (u:=u) (v:=v)) with hh|hh <;>
    simp only[hh.1,hh.2] at he1 he2 <;> simp at he1 he2 <;> omega

theorem rem_not_cycle_vertex {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (Q:ProtectedCycle S E){u v:V}(hr:Removable S E Q.P u v)(hd:deg S E u=2):
    u∉Q.C :=by
  intro hu
  have hsub:nbr Q.C Q.P u⊆nbr S E u:=by
    intro w hw
    have ha:Adj Q.P u w:=(nbr_mem Q.valid _ _).1 hw
    apply (nbr_mem hG _ _).2
    exact ha.imp (fun h=>Q.edges_subset h) (fun h=>Q.edges_subset h)
  have heq:nbr Q.C Q.P u=nbr S E u:=by
    apply eq_of_subset_of_card_le hsub
    have h1:=Q.degree2 u hu
    unfold deg at hd h1
    omega
  have ha:Adj E u v:=(adj_iff_edge hG _ _).2 hr.1
  have hmem:v∈nbr Q.C Q.P u:=by rw[heq];exact (nbr_mem hG _ _).2 ha
  exact hr.2.1 ((adj_iff_edge Q.valid _ _).1 ((nbr_mem Q.valid _ _).1 hmem))

theorem switch_removable {S:Finset V}{E P:Finset (V×V)}(hG:GraphValid S E)
    {u v w:V}(hr:Removable S E P u v)(hw:Adj E u w)(hvw:v≠w)(hd:deg S E u=2)
    (hOutside:edgeOf u w∉P): Removable S E P u w:=by
  have hv:Adj E u v:=(adj_iff_edge hG _ _).2 hr.1
  have huv:u≠v:=(adj_mem hG hv).2.2
  have huw:u≠w:=(adj_mem hG hw).2.2
  let e:=edgeOf u v
  let f:=edgeOf u w
  have hfe:f∈E:=(adj_iff_edge hG _ _).1 hw
  have hef:e≠f:=by
    intro hh
    exact hvw (edgeOf_ne hG hv hw hh)
  have hnbr:nbr S E u={v,w}:=nbr_eq_pair hG hv hw hvw hd
  have hOnly{x:V}(ha:Adj (E.erase e) u x):x=w:=by
    obtain ⟨ha',hne⟩:=(erase_adj_iff hG _ _).1 ha
    have hx:x∈nbr S E u:=(nbr_mem hG _ _).2 ha'
    rw[hnbr,mem_insert,mem_singleton] at hx
    rcases hx with rfl|hx
    · exact False.elim (hne rfl)
    · exact hx
  let φ:V→V:=fun x=>if x=u then w else x
  have hφstep{x y:V}(ha:Adj (E.erase e) x y):
      φ x=φ y∨Adj (E.erase f) (φ x) (φ y):=by
    by_cases hxu:x=u
    · subst x
      have he:=hOnly ha
      subst y
      left
      simp[φ,huw.symm]
    · by_cases hyu:y=u
      · subst y
        have he:=hOnly (adj_symm ha)
        subst x
        left
        simp[φ,huw.symm]
      · right
        have ha':Adj E x y:=((erase_adj_iff hG _ _).1 ha).1
        have hne:edgeOf x y≠f:=by
          intro he
          rcases edgeOf_same he with hh|hh
          · exact hxu hh.1
          · exact hyu hh.2
        have ha'':Adj (E.erase f) x y:=(erase_adj_iff hG _ _).2 ⟨ha',hne⟩
        simpa[φ,hxu,hyu] using ha''
  have hmap{x y:V}(ha:Relation.ReflTransGen (Adj (E.erase e)) x y):
      Relation.ReflTransGen (Adj (E.erase f)) (φ x) (φ y):=by
    induction ha with
    | refl=>exact .refl
    | tail hp ha ih=>
      rcases hφstep ha with he|he
      · exact he ▸ ih
      · exact ih.tail he
  refine ⟨hfe,hOutside,?_⟩
  have hall(x:V)(hx:x∈S):Relation.ReflTransGen (Adj (E.erase f)) v x:=by
    by_cases hxu:x=u
    · subst x
      exact Relation.ReflTransGen.single ((erase_adj_iff hG _ _).2 ⟨adj_symm hv,by simpa[edgeOf_symm v u] using hef⟩)
    · have hp:=hr.2.2 v (adj_mem hG hv).2.1 x hx
      have hm:=hmap hp
      simpa[φ,huv.symm,hxu] using hm
  intro x hx y hy
  exact (reach_symm (hall x hx)).trans (hall y hy)

theorem protected_high_removable {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)(hc:Connected S E)
    (Q:ProtectedCycle S E)(hn:2≤S.card)(hex:∃u v,Removable S E Q.P u v):
    ∃u v,Removable S E Q.P u v∧3≤deg S E u :=by
  classical
  by_contra! hnHigh
  have hd(u v:V)(hr:Removable S E Q.P u v):deg S E u=2:=by
    have hlo:2≤deg S E u:=(removable_deg hG hn hr).1
    have hhi:=hnHigh u v hr
    omega
  let R:=S.filter (fun u=>∃v,Removable S E Q.P u v)
  have hRn:R.Nonempty:=by
    obtain ⟨u,v,hr⟩:=hex
    have ha:Adj E u v:=(adj_iff_edge hG _ _).2 hr.1
    exact ⟨u,mem_filter.mpr ⟨(adj_mem hG ha).1,v,hr⟩⟩
  have hRout:∀u∈R,u∉Q.C:=by
    intro u hu
    obtain ⟨_,v,hr⟩:=mem_filter.mp hu
    exact rem_not_cycle_vertex hG Q hr (hd u v hr)
  have hRc:ClosedPart S E R:=by
    refine ⟨filter_subset _ _,?_⟩
    intro u hu w ha
    obtain ⟨_,v,hr⟩:=mem_filter.mp hu
    have hv:Adj E u v:=(adj_iff_edge hG _ _).2 hr.1
    by_cases he:w=v
    · subst w
      exact mem_filter.mpr ⟨(adj_mem hG hv).2.1,u,removable_symm hr⟩
    · have hno:edgeOf u w∉Q.P:=by
        intro hm
        have hp:Adj Q.P u w:=(adj_iff_edge Q.valid _ _).2 hm
        exact hRout u hu (adj_mem Q.valid hp).1
      have hr':=switch_removable hG hr ha (fun hh=>he hh.symm) (hd u v hr) hno
      exact mem_filter.mpr ⟨(adj_mem hG ha).2.1,u,removable_symm hr'⟩
  obtain ⟨u,hu⟩:=hRn
  obtain ⟨z,hz⟩:=Q.Cnonempty
  have hpath:=hc u (hRc.1 hu) z (Q.subset hz)
  exact hRout z (reach_closed hRc hu hpath) hz

theorem extra_removable {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)(hc:Connected S E)
    (Q:ProtectedCycle S E)(hcard:S.card<E.card):
    ∃u v,Removable S E Q.P u v :=by
  obtain ⟨F,c,hP,hFE,hGF,hCF,hFcard,_⟩:=build_cycle_spanning hG hc Q
  have hne:(E\F).Nonempty:=by
    apply card_pos.mp
    rw[card_sdiff_of_subset hFE,hFcard]
    omega
  obtain ⟨e,he⟩:=hne
  have heE:e∈E:=(mem_sdiff.mp he).1
  have heF:e∉F:=(mem_sdiff.mp he).2
  have hPno:e∉Q.P:=fun hh=>heF (hP hh)
  have heq:edgeOf e.1 e.2=e:=by
    have hlt: e.1<e.2:=(hG e heE).2.2
    rcases e with ⟨u,v⟩
    simp[edgeOf,min_eq_left hlt.le,max_eq_right hlt.le]
  refine ⟨e.1,e.2,?_⟩
  unfold Removable
  rw[heq]
  refine ⟨heE,hPno,?_⟩
  intro u hu v hv
  have hSub:F⊆E.erase e:=by
    intro x hx
    exact mem_erase.mpr ⟨fun heq=>heF (heq ▸ hx),hFE hx⟩
  exact reach_mono hSub (hCF u hu v hv)

theorem erase_leaf_count {S:Finset V}{E P:Finset (V×V)}(hG:GraphValid S E)
    {u v:V}(hr:Removable S E P u v)(hu:3≤deg S E u):
    (bfsLeaves S (E.erase (edgeOf u v))).card≤(bfsLeaves S E).card+1 :=by
  have hSub:bfsLeaves S (E.erase (edgeOf u v))⊆insert v (bfsLeaves S E):=by
    intro x hx
    have hd:=erase_degree hG hr.1 x
    have hn:deg S (E.erase (edgeOf u v)) x=1:=(mem_filter.mp hx).2
    have hxS:x∈S:=(mem_filter.mp hx).1
    have hEnds:x=(edgeOf u v).1∨x=(edgeOf u v).2 ↔ x=u∨x=v:=by
      rcases (edgeOf_endpoints (u:=u) (v:=v)) with hh|hh <;> simp[hh.1,hh.2,or_comm]
    simp only[hEnds] at hd
    by_cases hxv:x=v
    · exact mem_insert.mpr (Or.inl hxv)
    · have hxu:x≠u:=by
        intro hx'
        subst x
        simp at hd
        omega
      have hdeg:deg S E x=1:=by simp[hxu,hxv] at hd;omega
      exact mem_insert_of_mem (mem_filter.mpr ⟨hxS,hdeg⟩)
  have hC:=card_le_card hSub
  have hI:=card_insert_le (s:=bfsLeaves S E) (a:=v)
  omega

theorem prune_cycle_spanning {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)(hc:Connected S E)
    (Q:ProtectedCycle S E)(hn:2≤S.card):
    ∃F:Finset (V×V),∃c:V→Bool,F⊆E∧GraphValid S F∧Connected S F∧F.card=S.card∧
      (∀v∈S,1≤deg S F v)∧StrongColor S F c∧
      F.card+(bfsLeaves S F).card≤E.card+(bfsLeaves S E).card :=by
  classical
  have IH:∀k:ℕ,∀ E:Finset (V×V),E.card=k→GraphValid S E→Connected S E→
      (Q.P⊆E)→∃F:Finset (V×V),∃c:V→Bool,F⊆E∧GraphValid S F∧Connected S F∧F.card=S.card∧
      (∀v∈S,1≤deg S F v)∧StrongColor S F c∧
      F.card+(bfsLeaves S F).card≤E.card+(bfsLeaves S E).card :=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro E' heq hG' hc' hP
      let Q':ProtectedCycle S E':=
        ⟨Q.C,Q.P,Q.color,Q.Cnonempty,Q.subset,hP,Q.valid,Q.connected,Q.card_eq,Q.degree2,Q.both⟩
      obtain ⟨F,c,hPf,hFe,hGf,hCf,hFcard,hMin,hCol⟩:=build_cycle_spanning hG' hc' Q'
      by_cases hEq:E'.card=S.card
      · have hSame:F=E':=eq_of_subset_of_card_le hFe (by omega)
        subst F
        exact ⟨E',c,Subset.rfl,hG',hc',hEq,hMin,hCol,le_rfl⟩
      · have hCard:=card_le_card hFe
        have hlt:S.card<E'.card:=by omega
        obtain ⟨u,v,hr,hHigh⟩:=protected_high_removable hG' hc' Q' hn (extra_removable hG' hc' Q' hlt)
        let F':=E'.erase (edgeOf u v)
        have hsmall:F'.card<k:=by
          have he:=hr.1
          have hpos:=card_pos.mpr ⟨_,he⟩
          unfold F'
          rw[card_erase_of_mem he]
          omega
        have hP':Q.P⊆F':=by
          intro e he
          exact mem_erase.mpr ⟨fun hh=>hr.2.1 (hh ▸ he),hP he⟩
        obtain ⟨F'',c',hsub,hG'',hC'',hcard,hmin,hCol',hB⟩:=
          ih _ hsmall F' rfl (erase_valid hG' _) hr.2.2 hP'
        refine ⟨F'',c',hsub.trans (erase_subset _ _),hG'',hC'',hcard,hmin,hCol',?_⟩
        have hLeaves:=erase_leaf_count hG' hr hHigh
        have hC':F'.card+1=E'.card:=by
          unfold F'
          rw[card_erase_of_mem hr.1]
          have hp:=card_pos.mpr ⟨_,hr.1⟩
          omega
        change (bfsLeaves S F').card≤(bfsLeaves S E').card+1 at hLeaves
        omega
  exact IH _ E rfl hG hc Q.edges_subset

end TotalAnnihilation
