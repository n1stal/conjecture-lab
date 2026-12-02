module
public import TDPrune
public import TDClosed

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

theorem nbr_eq_singleton {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)
    {u v:V}(hv:Adj E u v)(hd:deg S E u=1):nbr S E u={v}:=by
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr ((nbr_mem h _ _).2 hv)
  · unfold deg at hd
    simp[hd]

theorem nbr_eq_pair {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)
    {u v w:V}(hv:Adj E u v)(hw:Adj E u w)(hne:v≠w)(hd:deg S E u=2):
    nbr S E u={v,w}:=by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    simp only[mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (nbr_mem h _ _).2 hv
    · exact (nbr_mem h _ _).2 hw
  · unfold deg at hd
    simp[hd,hne]

theorem hairy_component {S:Finset V}{E:Finset (V×V)}(h:Good S E)
    {u:V}(hu:u∈S)(d:ℕ)(hd:3≤d)(hhigh:d<deg S E u)
    (hns:∀v,Adj E u v→¬SafeNeighbor S E u v):
    ∃H D:Finset V,H.Nonempty∧ClosedPart S E H∧TD H (restrictEdges E H) D∧
      (restrictEdges E H).card-excess H (restrictEdges E H) d≤(d:ℤ)*(H.card-D.card) :=by
  classical
  let Q:=nbr S E u
  let B:=Q.filter (fun v=>deg S E v≠1)
  have hB:B⊆Q:=filter_subset _ _
  have hQ:Q⊆S:=nbr_subset _
  have huQ:u∉Q:=nbr_self_not h.1 _
  have hclass(v:V)(hv:v∈B):
      deg S E v=2 ∧ ∃w,Adj E v w∧w≠u∧deg S E w=1:=by
    have hv':=mem_filter.mp hv
    have hh:Adj E u v:=(nbr_mem h.1 _ _).1 hv'.1
    exact (nonsafe_classify h hh (hns v hh)).resolve_left hv'.2
  let tail(v:↥B):V:=Classical.choose (hclass v.val v.property).2
  have htail(v:↥B):Adj E v.val (tail v)∧tail v≠u∧deg S E (tail v)=1:=
    Classical.choose_spec (hclass v.val v.property).2
  have htailnbr(v:↥B):nbr S E (tail v)={v.val}:=
    nbr_eq_singleton h.1 (adj_symm (htail v).1) (htail v).2.2
  have hBnbr(v:↥B):nbr S E v.val={u,tail v}:=
    nbr_eq_pair h.1 (adj_symm ((nbr_mem h.1 _ _).1 (hB v.property))) (htail v).1
      (htail v).2.1.symm (hclass _ v.property).1
  let T:=B.attach.image tail
  have ht_mem(t:V):t∈T↔∃v:↥B,tail v=t:=by
    simp[T]
  have hT:T⊆S:=by
    intro t ht
    obtain ⟨v,rfl⟩:=(ht_mem t).1 ht
    exact (adj_mem h.1 (htail v).1).2.1
  have huT:u∉T:=by
    intro hm
    obtain ⟨v,hv⟩:=(ht_mem u).1 hm
    exact (htail v).2.1 hv
  have hTQ:Disjoint Q T:=by
    apply disjoint_left.mpr
    intro t htq htt
    obtain ⟨v,rfl⟩:=(ht_mem t).1 htt
    have hmt:u∈nbr S E (tail v):=(nbr_mem h.1 _ _).2 (adj_symm ((nbr_mem h.1 _ _).1 htq))
    rw[htailnbr] at hmt
    exact huQ (mem_singleton.mp hmt ▸ hB v.property)
  have hTcard:T.card=B.card:=by
    unfold T
    rw[card_image_of_injOn]
    · simp
    · intro v hv w hw he
      apply Subtype.ext
      have he':nbr S E (tail v)=nbr S E (tail w):=congrArg (nbr S E) he
      rw[htailnbr v,htailnbr w] at he'
      exact singleton_inj.mp he'
  let H:=insert u (Q∪T)
  have hH:ClosedPart S E H:=by
    refine ⟨?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hZ
      · exact hu
      · exact (mem_union.mp hZ).elim (fun hx=>hQ hx) (fun hx=>hT hx)
    · intro z hz x hx
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_insert_of_mem (mem_union_left _ ((nbr_mem h.1 _ _).2 hx))
      · rcases mem_union.mp hz with hz|hz
        · by_cases hb:z∈B
          · have ht:x∈nbr S E z:=(nbr_mem h.1 _ _).2 hx
            have ht':x∈({u,tail ⟨z,hb⟩}:Finset V):=by rw[←hBnbr ⟨z,hb⟩];exact ht
            rcases mem_insert.mp ht' with rfl|ht'
            · exact mem_insert_self _ _
            · have he:=mem_singleton.mp ht'
              exact mem_insert_of_mem (mem_union_right _ ((ht_mem x).2 ⟨⟨z,hb⟩,he.symm⟩))
          · have hdeg:deg S E z=1:=by
              by_contra hne
              exact hb (mem_filter.mpr ⟨hz,hne⟩)
            have hr:=nbr_eq_singleton h.1 (adj_symm ((nbr_mem h.1 _ _).1 hz)) hdeg
            have hmem:x∈nbr S E z:=(nbr_mem h.1 _ _).2 hx
            rw[hr] at hmem
            exact mem_insert.mpr (Or.inl (mem_singleton.mp hmem))
        · obtain ⟨v,rfl⟩:=(ht_mem z).1 hz
          have hm:x∈nbr S E (tail v):=(nbr_mem h.1 _ _).2 hx
          rw[htailnbr] at hm
          exact mem_insert_of_mem (mem_union_left _ (mem_singleton.mp hm ▸ hB v.property))
  have huQT:u∉Q∪T:=by simp[huQ,huT]
  have hHcard:H.card=1+Q.card+B.card:=by
    unfold H
    rw[card_insert_of_notMem huQT,card_union_of_disjoint hTQ,hTcard]
    omega
  have hsumQ:∑z∈Q,deg S E z=Q.card+B.card:=by
    have hval(z:V)(hz:z∈Q):deg S E z=1+if z∈B then 1 else 0:=by
      by_cases hb:z∈B
      · simp[hb,(hclass z hb).1]
      · have he:deg S E z=1:=by
          by_contra hh
          exact hb (mem_filter.mpr ⟨hz,hh⟩)
        simp[hb,he]
    rw[sum_congr rfl hval, sum_add_distrib]
    have hfilter:Q.filter (·∈B)=B:=by ext z;simp;exact fun hz=>hB hz
    rw[←sum_filter,hfilter]
    simp
  have hsumT:∑z∈T,deg S E z=B.card:=by
    have hval(z:V)(hz:z∈T):deg S E z=1:=by
      obtain ⟨v,rfl⟩:=(ht_mem z).1 hz
      exact (htail v).2.2
    rw[sum_congr rfl hval]
    simp[hTcard]
  have hEdge:(restrictEdges E H).card=Q.card+B.card:=by
    have he:=degree_sum (restrict_valid h.1 (T:=H))
    have hs:∑z∈H,deg H (restrictEdges E H) z=∑z∈H,deg S E z:=sum_congr rfl (fun z hz=>closed_deg h.1 hH hz)
    rw[hs] at he
    change ∑z∈insert u (Q∪T),deg S E z=2*(restrictEdges E H).card at he
    rw[sum_insert huQT,sum_union hTQ,hsumQ,hsumT] at he
    have huQcard:deg S E u=Q.card:=rfl
    omega
  have hEx:(Q.card:ℤ)-d≤excess H (restrictEdges E H) d:=by
    unfold excess
    have hum:u∈H:=mem_insert_self _ _
    rw[←sum_erase_add _ _ hum,closed_deg h.1 hH hum]
    have hnon:0≤∑v∈H.erase u,max 0 ((deg H (restrictEdges E H) v:ℤ)-d):=
      sum_nonneg fun _ _=>le_max_left _ _
    have huQcard:deg S E u=Q.card:=rfl
    omega
  have hq:d<Q.card:=hhigh
  have htdHelper(D:Finset V)(hD:D⊆H)(huD:u∈D)(hbD:B⊆D)(hN:∃x∈D,Adj E u x):
      TD H (restrictEdges E H) D:=by
    refine ⟨hD,?_⟩
    intro z hz
    have hl(v:V)(hv:v∈D)(he:Adj E z v):Adj (restrictEdges E H) z v:=
      restrict_adj.mpr ⟨hz,hD hv,he⟩
    rcases mem_insert.mp hz with rfl|hz
    · obtain ⟨x,hx,ha⟩:=hN
      exact ⟨x,hx,hl x hx ha⟩
    · rcases mem_union.mp hz with hz|hz
      · exact ⟨u,huD,hl u huD (adj_symm ((nbr_mem h.1 _ _).1 hz))⟩
      · obtain ⟨v,rfl⟩:=(ht_mem z).1 hz
        exact ⟨v.val,hbD v.property,hl _ (hbD v.property) (adj_symm (htail v).1)⟩
  by_cases hb:B.Nonempty
  · let D:=insert u B
    have hD:D⊆H:=by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (hB hz))
    obtain ⟨v,hv⟩:=hb
    have htd:=htdHelper D hD (mem_insert_self _ _) (subset_insert _ _) ⟨v,mem_insert_of_mem hv,(nbr_mem h.1 _ _).1 (hB hv)⟩
    have hDcard:D.card=1+B.card:=by rw[show D=insert u B from rfl,card_insert_of_notMem (fun hm=>huQ (hB hm))];omega
    refine ⟨H,D,⟨u,mem_insert_self _ _⟩,hH,htd,?_⟩
    have hBcard:=card_le_card hB
    rw[hEdge,hHcard,hDcard]
    push_cast
    have h1:(B.card:ℤ)≤Q.card:=by omega
    have h2:(d:ℤ)≤Q.card:=by omega
    have h3:2*(Q.card:ℤ)≤(d:ℤ)*Q.card:=by nlinarith [mul_nonneg (show (0:ℤ)≤(d:ℤ)-2 by omega) (show (0:ℤ)≤(Q.card:ℤ) by omega)]
    linarith
  · have hBempty:B=∅:=not_nonempty_iff_eq_empty.mp hb
    obtain ⟨v,hv⟩:=card_pos.mp (show 0<Q.card by omega)
    have hvu:v≠u:=fun he=>huQ (he ▸ hv)
    let D:Finset V:={u,v}
    have hD:D⊆H:=by
      intro z hz
      simp only[D,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ hv)
    have htd:=htdHelper D hD (by simp[D]) (by simp[hBempty]) ⟨v,by simp[D],(nbr_mem h.1 _ _).1 hv⟩
    refine ⟨H,D,⟨u,mem_insert_self _ _⟩,hH,htd,?_⟩
    have hDcard:D.card=2:=by simp[D,hvu.symm]
    rw[hEdge,hHcard,hDcard,hBempty,card_empty]
    push_cast
    have hBzero:B.card=0:=by simp[hBempty]
    have h3:(d:ℤ)≤(d:ℤ)*((Q.card:ℤ)-1):=by nlinarith [mul_nonneg (show (0:ℤ)≤(d:ℤ) by omega) (show (0:ℤ)≤(Q.card:ℤ)-2 by omega)]
    nlinarith

end TotalAnnihilation
