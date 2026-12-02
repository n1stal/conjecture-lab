module
public import TDCyclePrune
public import TDGraffiti299

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V:Type*} [LinearOrder V]

theorem strong_color_td {S:Finset V}{E:Finset (V×V)}(hmin:∀v∈S,1≤deg S E v)
    (c:V→Bool)(hc:StrongColor S E c):
    ∃D:Finset V,TD S E D ∧ 2*D.card≤S.card+(bfsLeaves S E).card :=by
  classical
  let B:=bfsLeaves S E
  have hExists(v:↥B):∃u∈S,Adj E v.val u:=deg_pos_iff.mp (hmin _ (mem_filter.mp v.property).1)
  let pick(v:↥B):V:=Classical.choose (hExists v)
  have hpick(v:↥B):pick v∈S∧Adj E v.val (pick v):=Classical.choose_spec (hExists v)
  let C:=B.attach.image pick
  have hC:C⊆S:=by
    intro v hv
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
    exact (hpick w).1
  have hCcard:C.card≤B.card:=(card_image_le.trans (by simp))
  let F(b:Bool):Finset V:=S.filter (fun v=>c v=b)
  let D(b:Bool):Finset V:=F b∪C
  have hD(b:Bool):TD S E (D b):=by
    refine ⟨union_subset (filter_subset _ _) hC,?_⟩
    intro v hv
    by_cases hbad:2≤deg S E v
    · obtain ⟨x,hx,y,hy,ha,hb,hneq⟩:=hc v hv hbad
      by_cases hxb:c x=b
      · exact ⟨x,mem_union_left _ (mem_filter.mpr ⟨hx,hxb⟩),ha⟩
      · have hyb:c y=b:=by
          cases hxx:c x <;> cases hyy:c y <;> cases b <;> simp_all
        exact ⟨y,mem_union_left _ (mem_filter.mpr ⟨hy,hyb⟩),hb⟩
    · have hleaf:deg S E v=1:=by have h1:=hmin v hv;omega
      let vs:↥B:=⟨v,mem_filter.mpr ⟨hv,hleaf⟩⟩
      exact ⟨pick vs,mem_union_right _ (mem_image.mpr ⟨vs,mem_attach _ _,rfl⟩),(hpick vs).2⟩
  have hU:D false∪D true=S:=by
    apply subset_antisymm (union_subset (hD false).1 (hD true).1)
    intro x hx
    cases hcol:c x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hcol⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,hcol⟩))
  have hI:D false∩D true=C:=by
    ext x
    simp only [D,mem_inter,mem_union,F,mem_filter]
    cases hcol:c x <;> simp[hcol] <;> tauto
  have hsum:=card_union_add_card_inter (D false) (D true)
  rw[hU,hI] at hsum
  change ∃D:Finset V,TD S E D∧2*D.card≤S.card+B.card
  by_cases hcmp:(D false).card≤(D true).card
  · exact ⟨D false,hD false,by omega⟩
  · exact ⟨D true,hD true,by omega⟩

theorem cycle_degree_two_bound {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)(hc:Connected S E)
    (Q:ProtectedCycle S E)(hn:2≤S.card):
    ∃D:Finset V,TD S E D∧2*D.card≤E.card+(bfsLeaves S E).card:=by
  obtain ⟨F,c,hFE,hGF,hCF,hFc,hMin,hCol,hB⟩:=prune_cycle_spanning hG hc Q hn
  obtain ⟨D,hD,hcard⟩:=strong_color_td hMin c hCol
  exact ⟨D,td_mono hD hFE,by omega⟩

theorem cycle_cutoff_two {S:Finset V}{E:Finset (V×V)}{A:Finset V}
    (hG:GraphValid S E)(hminG:∀v∈S,1≤deg S E v)(hc:Connected S E)
    (h:Optimal S E A){v:V}(hv:v∈S\A)
    (hmin:∀w∈S\A,deg S E v≤deg S E w)(hd:deg S E v=2)
    (Q:ProtectedCycle S E)(hn:2≤S.card):
    ∃D,TD S E D∧D.card≤A.card:=by
  classical
  have hL:bfsLeaves S E⊆A:=by
    intro x hx
    obtain ⟨hm,hleaf⟩:=mem_filter.mp hx
    by_contra hn
    have hp:=hmin x (mem_sdiff.mpr ⟨hm,hn⟩)
    omega
  have hdeg:∀x∈A,deg S E x=2-(if x∈bfsLeaves S E then 1 else 0):=by
    intro x hx
    have hle:=optimal_order h hx hv
    have hpos:=hminG x (h.1.1 hx)
    by_cases hleaf:deg S E x=1
    · have hm:x∈bfsLeaves S E:=mem_filter.mpr ⟨h.1.1 hx,hleaf⟩
      simp[hm,hleaf]
    · have hm:x∉bfsLeaves S E:=fun hh=>hleaf (mem_filter.mp hh).2
      simp[hm]
      omega
  have hmass:mass S E A+(bfsLeaves S E).card=2*A.card:=by
    unfold mass
    have hval:∀x∈A,deg S E x+(if x∈bfsLeaves S E then 1 else 0)=2:=by
      intro x hx
      have hh:=hdeg x hx
      split_ifs at * <;> omega
    have heq:A.filter (·∈bfsLeaves S E)=bfsLeaves S E:=by
      ext x
      simp
      exact fun hx=>hL hx
    have hsum:=sum_congr (s₁:=A) rfl hval
    rw[sum_add_distrib,←sum_filter,heq] at hsum
    simpa[mul_comm] using hsum
  have hslack:=cutoff_slack h hv
  obtain ⟨D,hD,hBound⟩:=cycle_degree_two_bound hG hc Q hn
  exact ⟨D,hD,by omega⟩

theorem protected_cycle_dom_ann {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)(hc:Connected S E)
    (Q:ProtectedCycle S E)(hn:3≤S.card):
    totalDominationNumber S E≤annihilationNumber S E:=by
  have hvz:BoundedVizing V:=bounded_vizing
  obtain ⟨A,hA⟩:=optimal_exists S E
  have hminG:=connected_min hG hc (by omega)
  have hE:=connected_edge_nonempty hG hc (by omega)
  obtain ⟨v,hv,hmin⟩:=cutoff_exists hG hE hA
  have hD:∃D,TD S E D∧D.card≤A.card:=by
    have hpos:=hminG v (mem_sdiff.mp hv).1
    by_cases h1:deg S E v=1
    · exact cutoff_one_strong hG hc hn hA hv h1
    · by_cases h2:deg S E v=2
      · exact cycle_cutoff_two hG hminG hc hA hv hmin h2 Q (by omega)
      · exact cutoff_ge_three hvz (connected_good hG hc hn) hA hv hmin (by omega)
  obtain ⟨D,hD,hcard⟩:=hD
  rw[annihilationNumber_eq hA]
  exact (domination_number_le hD).trans hcard

#print axioms protected_cycle_dom_ann
end TotalAnnihilation
