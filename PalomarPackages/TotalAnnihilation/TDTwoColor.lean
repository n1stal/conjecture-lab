module
public import TDBFS

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

def depthColor (p:Bool)(k:ℕ):Bool:=decide (((k+(if p then 1 else 0))/2)%2=0)

theorem color_gap (p:Bool)(k:ℕ)(hk:0<k):depthColor p (k-1)≠depthColor p (k+1):=by
  cases p <;> unfold depthColor <;> simp only[Bool.false_eq_true,ite_false,ite_true,decide_eq_decide,ne_eq] <;> omega

theorem color_same_gap (k:ℕ)(hk:0<k):
    depthColor false (k-1)≠depthColor false k ∨ depthColor true (k-1)≠depthColor true k :=by
  unfold depthColor
  simp only[Bool.false_eq_true,ite_false,ite_true,ne_eq,decide_eq_decide]
  omega

def BiColor (S:Finset V)(E:Finset (V×V))(r:V)(p:Bool)(v:V):Prop:=
  ∃x∈S,∃y∈S,Adj E v x∧Adj E v y∧depthColor p (depth E r x)≠depthColor p (depth E r y)

noncomputable def badSet (S:Finset V)(E:Finset (V×V))(r:V)(p:Bool):Finset V:=by
  classical
  exact S.filter (fun v=>¬BiColor S E r p v)

noncomputable def badNonleaf (S:Finset V)(E:Finset (V×V))(r:V)(p:Bool):Finset V:=by
  classical
  exact (S.erase r).filter (fun v=>2≤deg S E v∧¬BiColor S E r p v)

theorem mem_badNonleaf {S:Finset V}{E:Finset (V×V)}{r v:V}{p:Bool}:
    v∈badNonleaf S E r p ↔ v∈S.erase r ∧ 2≤deg S E v∧¬BiColor S E r p v:=by
  classical
  rw[badNonleaf,mem_filter]

def bfsLeaves (S:Finset V)(E:Finset (V×V)):Finset V:=S.filter (fun v=>deg S E v=1)

theorem successor_bicolor {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    {r v w:V}(hr:r∈S)(hv:v∈S)(hvr:v≠r)(hw:Adj E v w)
    (hd:depth E r w=depth E r v+1)(p:Bool):
    BiColor S E r p v :=by
  obtain ⟨u,hu,ha,hd'⟩:=exists_parent h hc hr hv hvr
  refine ⟨u,hu,w,(adj_mem h hw).2.1,adj_symm ha,hw,?_⟩
  have he:depth E r u=depth E r v-1:=by omega
  rw[he,hd]
  exact color_gap p _ (depth_pos hc hr hv hvr)

theorem equal_bicolor {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    {r v w:V}(hr:r∈S)(hv:v∈S)(hvr:v≠r)(hw:Adj E v w)
    (hd:depth E r w=depth E r v):
    BiColor S E r false v ∨ BiColor S E r true v :=by
  obtain ⟨u,hu,ha,hd'⟩:=exists_parent h hc hr hv hvr
  have he:depth E r u=depth E r v-1:=by omega
  have hp:=color_same_gap _ (depth_pos hc hr hv hvr)
  rcases hp with hp|hp
  · exact Or.inl ⟨u,hu,w,(adj_mem h hw).2.1,adj_symm ha,hw,by rw[he,hd];exact hp⟩
  · exact Or.inr ⟨u,hu,w,(adj_mem h hw).2.1,adj_symm ha,hw,by rw[he,hd];exact hp⟩

theorem bad_has_extra {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S)(p:Bool){v:V}(hv:v∈badNonleaf S E r p):
    ∃e∈E\parents h hc r hr,v=e.1∨v=e.2 :=by
  classical
  obtain ⟨hvS,hvdeg,hbad⟩:=mem_badNonleaf.mp hv
  let vs:↥(S.erase r):=⟨v,hvS⟩
  let par:=parent h hc r hr vs
  have hpar:=parent_mem h hc r hr vs
  have hparAdj:Adj E v par:=adj_symm hpar.2.1
  have hparNbr:par∈nbr S E v:=(nbr_mem h _ _).2 hparAdj
  have hNonempty:((nbr S E v).erase par).Nonempty:=by
    apply card_pos.mp
    rw[card_erase_of_mem hparNbr]
    unfold deg at hvdeg
    omega
  obtain ⟨u,hu⟩:=hNonempty
  have huPar:u≠par:=(mem_erase.mp hu).1
  have hAdj:Adj E v u:=(nbr_mem h _ _).1 (mem_of_mem_erase hu)
  have hdep:=depth_adj h hc hr hAdj
  have hle:depth E r u≤depth E r v:=by
    by_contra! hh
    have hEq:depth E r u=depth E r v+1:=by omega
    exact hbad (successor_bicolor h hc hr (mem_of_mem_erase hvS) (mem_erase.mp hvS).1 hAdj hEq p)
  let e:=edgeOf v u
  have hem:e∈E:=(adj_iff_edge h _ _).1 hAdj
  have hno:e∉parents h hc r hr:=parent_edge_no_other h hc r hr vs hle huPar
  refine ⟨e,mem_sdiff.mpr ⟨hem,hno⟩,?_⟩
  rcases (edgeOf_endpoints (u:=v) (v:=u)) with hh|hh
  · exact Or.inl hh.1.symm
  · exact Or.inr hh.2.symm

theorem bad_incidence_bound {S:Finset V}{E F:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S)(hF:F⊆E)(e:V×V)(he:e∈F):
    ((if e.1∈badNonleaf S E r false then 1 else 0):ℕ)+(if e.2∈badNonleaf S E r false then 1 else 0)+
      (if e.1∈badNonleaf S E r true then 1 else 0)+(if e.2∈badNonleaf S E r true then 1 else 0)≤2 :=by
  classical
  have ha:Adj E e.1 e.2:=Or.inl (hF he)
  have hdepth:=depth_adj h hc hr ha
  have hs:=adj_mem h ha
  by_cases hlt:depth E r e.1<depth E r e.2
  · have hEq:depth E r e.2=depth E r e.1+1:=by omega
    have hn(p:Bool):e.1∉badNonleaf S E r p:=by
      intro hm
      obtain ⟨hv,_,hb⟩:=mem_badNonleaf.mp hm
      exact hb (successor_bicolor h hc hr hs.1 (mem_erase.mp hv).1 ha hEq p)
    rw[ite_eq_right (hn false),ite_eq_right (hn true)]
    split_ifs <;> omega
  · by_cases hgt:depth E r e.2<depth E r e.1
    · have hEq:depth E r e.1=depth E r e.2+1:=by omega
      have hn(p:Bool):e.2∉badNonleaf S E r p:=by
        intro hm
        obtain ⟨hv,_,hb⟩:=mem_badNonleaf.mp hm
        exact hb (successor_bicolor h hc hr hs.2.1 (mem_erase.mp hv).1 (adj_symm ha) hEq p)
      rw[ite_eq_right (hn false),ite_eq_right (hn true)]
      split_ifs <;> omega
    · have hEq:depth E r e.2=depth E r e.1:=by omega
      have hn₁:¬(e.1∈badNonleaf S E r false∧e.1∈badNonleaf S E r true):=by
        rintro ⟨h1,h2⟩
        obtain ⟨hv,_,hb1⟩:=mem_badNonleaf.mp h1
        obtain ⟨_,_,hb2⟩:=mem_badNonleaf.mp h2
        exact (equal_bicolor h hc hr hs.1 (mem_erase.mp hv).1 ha hEq).elim hb1 hb2
      have hn₂:¬(e.2∈badNonleaf S E r false∧e.2∈badNonleaf S E r true):=by
        rintro ⟨h1,h2⟩
        obtain ⟨hv,_,hb1⟩:=mem_badNonleaf.mp h1
        obtain ⟨_,_,hb2⟩:=mem_badNonleaf.mp h2
        exact (equal_bicolor h hc hr hs.2.1 (mem_erase.mp hv).1 (adj_symm ha) hEq.symm).elim hb1 hb2
      split_ifs <;> simp_all

theorem bad_nonleaf_sum {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S):
    (badNonleaf S E r false).card+(badNonleaf S E r true).card≤2*(E\parents h hc r hr).card :=by
  classical
  let F:=E\parents h hc r hr
  have hind(p:Bool): (badNonleaf S E r p).card ≤
      ∑e∈F, (((if e.1∈badNonleaf S E r p then 1 else 0):ℕ)+(if e.2∈badNonleaf S E r p then 1 else 0)) :=by
    let B:=badNonleaf S E r p
    have hcount:B.card≤∑v∈B,(F.filter (fun e=>v=e.1∨v=e.2)).card :=by
      rw[card_eq_sum_ones]
      apply sum_le_sum
      intro v hv
      obtain ⟨e,he,hh⟩:=bad_has_extra h hc r hr p hv
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hh⟩⟩
    have hsum:∑v∈B,(F.filter (fun e=>v=e.1∨v=e.2)).card=
      ∑e∈F, (((if e.1∈B then 1 else 0):ℕ)+(if e.2∈B then 1 else 0)) :=by
      simp_rw[card_eq_sum_ones,sum_filter]
      rw[sum_comm]
      apply sum_congr rfl
      intro e he
      have hne:e.1≠e.2:=ne_of_lt (h _ (mem_sdiff.mp he).1).2.2
      have hx(v:V):((if v=e.1∨v=e.2 then 1 else 0):ℕ)=
          (if v=e.1 then 1 else 0)+(if v=e.2 then 1 else 0):=by
        by_cases h1:v=e.1
        · subst v; simp[hne]
        · by_cases h2:v=e.2
          · subst v; simp[hne.symm]
          · simp[h1,h2]
      simp_rw[hx,sum_add_distrib]
      simp
    exact hsum ▸ hcount
  have htotal:=Nat.add_le_add (hind false) (hind true)
  change _ ≤ 2*F.card
  refine htotal.trans ?_
  rw[←sum_add_distrib]
  calc
    _ ≤ ∑e∈F,(2:ℕ) :=by
      apply sum_le_sum
      intro e he
      have hb:=bad_incidence_bound h hc r hr (sdiff_subset : F⊆E) e he
      omega
    _ = _ :=by simp[mul_comm]

end TotalAnnihilation
