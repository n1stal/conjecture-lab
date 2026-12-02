module
public import TDTwoColor
public import TDCutoff

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

theorem mem_badSet {S:Finset V}{E:Finset (V×V)}{r v:V}{p:Bool}:
    v∈badSet S E r p↔v∈S∧¬BiColor S E r p v:=by
  classical
  rw[badSet,mem_filter]

theorem bad_card_bound {S:Finset V}{E:Finset (V×V)}
    (hmin:∀v∈S,1≤deg S E v)(r:V)(p:Bool):
    (badSet S E r p).card≤(bfsLeaves S E).card+1+(badNonleaf S E r p).card :=by
  classical
  have hsub:badSet S E r p⊆(bfsLeaves S E∪{r})∪badNonleaf S E r p:=by
    intro v hv
    have hm:=mem_badSet.mp hv
    by_cases hleaf:deg S E v=1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm.1,hleaf⟩))
    · by_cases hroot:v=r
      · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr hroot))
      · exact mem_union_right _ (mem_badNonleaf.mpr ⟨mem_erase.mpr ⟨hroot,hm.1⟩,by have hpos:=hmin v hm.1;omega,hm.2⟩)
  have hc:=card_le_card hsub
  have hu:=card_union_le (bfsLeaves S E∪{r}) (badNonleaf S E r p)
  have hu':=(card_union_le (bfsLeaves S E) {r})
  simp only[card_singleton] at hu'
  omega

theorem good_color_dominates {S:Finset V}{E:Finset (V×V)}(hmin:∀v∈S,1≤deg S E v)
    (r:V)(p:Bool):
    ∃D:Finset V,TD S E D ∧ 2*D.card≤S.card+(badSet S E r p).card :=by
  classical
  let B:=badSet S E r p
  have hExists(v:↥B):∃u∈S,Adj E v.val u:=deg_pos_iff.mp (hmin _ (mem_badSet.mp v.property).1)
  let pick(v:↥B):V:=Classical.choose (hExists v)
  have hpick(v:↥B):pick v∈S∧Adj E v.val (pick v):=Classical.choose_spec (hExists v)
  let C:=B.attach.image pick
  have hC:C⊆S:=by
    intro v hv
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
    exact (hpick w).1
  have hCcard:C.card≤B.card:=(card_image_le.trans (by simp))
  let F(b:Bool):Finset V:=S.filter (fun v=>depthColor p (depth E r v)=b)
  let D(b:Bool):Finset V:=F b∪C
  have hD(b:Bool):TD S E (D b):=by
    refine ⟨union_subset (filter_subset _ _) hC,?_⟩
    intro v hv
    by_cases hbad:BiColor S E r p v
    · obtain ⟨x,hx,y,hy,ha,hb,hneq⟩:=hbad
      by_cases hxb:depthColor p (depth E r x)=b
      · exact ⟨x,mem_union_left _ (mem_filter.mpr ⟨hx,hxb⟩),ha⟩
      · have hyb:depthColor p (depth E r y)=b:=by
          cases hxx:depthColor p (depth E r x) <;> cases hyy:depthColor p (depth E r y) <;> cases b <;> simp_all
        exact ⟨y,mem_union_left _ (mem_filter.mpr ⟨hy,hyb⟩),hb⟩
    · let vs:↥B:=⟨v,mem_badSet.mpr ⟨hv,hbad⟩⟩
      exact ⟨pick vs,mem_union_right _ (mem_image.mpr ⟨vs,mem_attach _ _,rfl⟩),(hpick vs).2⟩
  have hU:D false∪D true=S:=by
    apply subset_antisymm (union_subset (hD false).1 (hD true).1)
    intro x hx
    cases hcol:depthColor p (depth E r x)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hcol⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,hcol⟩))
  have hI:D false∩D true=C:=by
    ext x
    simp only [D,mem_inter,mem_union,F,mem_filter]
    cases hcol:depthColor p (depth E r x) <;> simp[hcol] <;> tauto
  have hsum:=card_union_add_card_inter (D false) (D true)
  rw[hU,hI] at hsum
  change ∃D:Finset V,TD S E D ∧ 2*D.card≤S.card+B.card
  by_cases hcmp:(D false).card≤(D true).card
  · exact ⟨D false,hD false,by omega⟩
  · exact ⟨D true,hD true,by omega⟩

theorem degree_two_bound {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (hmin:∀v∈S,1≤deg S E v)(hc:Connected S E)(hS:S.Nonempty):
    ∃D:Finset V,TD S E D ∧ 2*D.card≤E.card+(bfsLeaves S E).card+2 :=by
  classical
  obtain ⟨r,hr⟩:=hS
  have hN:=bad_nonleaf_sum hG hc r hr
  have hB0:=bad_card_bound hmin r false
  have hB1:=bad_card_bound hmin r true
  have hparents:parents hG hc r hr⊆E:=parents_subset hG hc r hr
  have hP: (E\parents hG hc r hr).card+S.card=E.card+1 :=by
    rw[card_sdiff_of_subset hparents,parents_card]
    have hC:=card_le_card hparents
    rw[parents_card] at hC
    have hpos:=card_pos.mpr ⟨r,hr⟩
    omega
  have hphase:∃p:Bool,(badSet S E r p).card+S.card≤E.card+(bfsLeaves S E).card+2:=by
    by_cases h0:(badSet S E r false).card+S.card≤E.card+(bfsLeaves S E).card+2
    · exact ⟨false,h0⟩
    · exact ⟨true,by omega⟩
  obtain ⟨p,hp⟩:=hphase
  obtain ⟨D,hD,hC⟩:=good_color_dominates hmin r p
  exact ⟨D,hD,by omega⟩

theorem cutoff_two {S:Finset V}{E:Finset (V×V)}{A:Finset V}
    (hG:GraphValid S E)(hminG:∀v∈S,1≤deg S E v)(hc:Connected S E)
    (h:Optimal S E A){v:V}(hv:v∈S\A)
    (hmin:∀w∈S\A,deg S E v≤deg S E w)(hd:deg S E v=2):
    ∃D,TD S E D∧D.card≤A.card+1:=by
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
  have hS:S.Nonempty:=⟨v,(mem_sdiff.mp hv).1⟩
  obtain ⟨D,hD,hBound⟩:=degree_two_bound hG hminG hc hS
  exact ⟨D,hD,by omega⟩

end TotalAnnihilation
