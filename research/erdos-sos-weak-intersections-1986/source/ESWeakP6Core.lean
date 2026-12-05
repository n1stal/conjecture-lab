module
public import ESWeakBase
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- A uniform host has no family above the trivial edge-star cardinality. -/
def WeakBaseline {α:Type*} [DecidableEq α] [Fintype α] (r:ℕ)
    (B:Finset (Finset α)) : Prop :=
  ∀ F:Finset (Finset α), WeakOK B F → F.card≤2^(Fintype.card α-r)

/-- The literal absence of a complete r-hypergraph on t vertices. -/
def HyperCliqueFree {α:Type*} [DecidableEq α] (r t:ℕ)
    (B:Finset (Finset α)) : Prop :=
  ∀ P:Finset α,P.card=t→∃ E:Finset α,E⊆P∧E.card=r∧E∉B

/-- The six actual edges in *any* chosen disjoint core and four-vertex
pool exclude baseline capacity. No relabelling premise. -/
theorem cone_excludes_baseline {α:Type*} [Fintype α] [DecidableEq α]
    {r:ℕ} {B:Finset (Finset α)} {R P:Finset α} (hr:2≤r)
    (hR:R.card=r-2) (hP:P.card=4) (hd:Disjoint R P)
    (hcone:∀ Q⊆P,Q.card=2→R∪Q∈B) : ¬WeakBaseline r B := by
  classical
  intro hbase
  let pool:=insert P (P.powersetCard 3)
  let rest:Finset α:=univ\(R∪P)
  let tails:=rest.powerset
  let F:Finset (Finset α):=(pool.product tails).image (fun q=>R∪q.1∪q.2)
  have hpool (U:Finset α)(hU:U∈pool):U⊆P∧3≤U.card:=by
    rcases mem_insert.mp hU with e|e
    · subst U; exact ⟨Subset.rfl,by omega⟩
    · exact ⟨(mem_powersetCard.mp e).1,by rw [(mem_powersetCard.mp e).2]⟩
  have hpoolc:pool.card=5:=by
    have hnot:P∉P.powersetCard 3:=by
      intro h; have :=(mem_powersetCard.mp h).2; omega
    simp only [pool,card_insert_of_notMem hnot,card_powersetCard,hP]
    decide
  have hrest:rest.card=Fintype.card α-r-2:=by
    have hc:(R∪P).card=R.card+P.card:=card_union_of_disjoint hd
    have hle:(R∪P).card≤Fintype.card α:=card_le_univ _
    rw [show rest=univ\(R∪P) by rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have hpairs (q:Finset α×Finset α)(hq:q∈pool.product tails):
      (R∪q.1∪q.2)∩P=q.1 ∧ (R∪q.1∪q.2)∩rest=q.2:=by
    have h1: q.1⊆P:=(hpool _ (mem_product.mp hq).1).1
    have h2: q.2⊆rest:=mem_powerset.mp (mem_product.mp hq).2
    have hdis : ∀x∈rest,x∉R∧x∉P:=by
      intro x hx
      simpa [rest,mem_sdiff,mem_union] using hx
    constructor
    · ext x
      simp only [mem_inter,mem_union]
      have hdx : x∈R→x∉P:=fun hx=>Finset.disjoint_left.mp hd hx
      have hdy : x∈q.2→x∉P:=fun hx=>(hdis x (h2 hx)).2
      have hsub:x∈q.1→x∈P:=fun hx=>h1 hx
      tauto
    · ext x
      simp only [mem_inter,mem_union]
      have hdR:x∈rest→x∉R:=fun hx=>(hdis x hx).1
      have hdP:x∈rest→x∉q.1:=fun hx hy=>(hdis x hx).2 (h1 hy)
      have hsub:x∈q.2→x∈rest:=fun hx=>h2 hx
      tauto
  have hFc:F.card=5*2^(Fintype.card α-r-2):=by
    change ((pool.product tails).image (fun q=>R∪q.1∪q.2)).card=_
    rw [card_image_of_injOn]
    · simp [tails,hrest,hpoolc]
    · intro p hp q hq he
      have h1:=congrArg (fun U:Finset α=>U∩P) he
      have h2:=congrArg (fun U:Finset α=>U∩rest) he
      rw [(hpairs p hp).1,(hpairs q hq).1] at h1
      rw [(hpairs p hp).2,(hpairs q hq).2] at h2
      exact Prod.ext h1 h2
  have hF:WeakOK B F:=by
    intro S hS T hT _
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hT
    have hp':=(hpool p.1 (mem_product.mp hp).1)
    have hq':=(hpool q.1 (mem_product.mp hq).1)
    have hu:(p.1∪q.1).card≤4:=by rw [←hP]; exact card_le_card (union_subset hp'.1 hq'.1)
    have hi:=card_union_add_card_inter p.1 q.1
    obtain ⟨Q,hQ,hQc⟩:=exists_subset_card_eq (show 2≤(p.1∩q.1).card by omega)
    have hQP:Q⊆P:=hQ.trans (inter_subset_left.trans hp'.1)
    refine ⟨R∪Q,hcone Q hQP hQc,?_⟩
    apply subset_inter
    · exact (union_subset_union Subset.rfl (hQ.trans inter_subset_left)).trans subset_union_left
    · exact (union_subset_union Subset.rfl (hQ.trans inter_subset_right)).trans subset_union_left
  have hcap:=hbase F hF
  have hle:(R∪P).card≤Fintype.card α:=card_le_univ _
  rw [card_union_of_disjoint hd,hR,hP] at hle
  rw [hFc,show Fintype.card α-r=Fintype.card α-r-2+2 by omega,pow_add] at hcap
  have hpos:0<2^(Fintype.card α-r-2):=Nat.pow_pos (by decide)
  norm_num at hcap
  omega

end ErdosSos1986
#print axioms ErdosSos1986.cone_excludes_baseline
