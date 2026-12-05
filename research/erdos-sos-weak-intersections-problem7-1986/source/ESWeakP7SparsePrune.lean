module
public import ESWeakP7SparseBase

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

/-- Remove one chosen vertex from each actual triangle. No point outside
its triangle is removed, and the total cost is at most the triangle count. -/
lemma remove_triangles {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (S:Finset α):
    ∃ K⊆S,K.card≤triangleCount G S∧triangleCount G (S\K)=0:=by
  classical
  have hnonempty : ∀ T:{T:Finset α // T∈triangles G S},∃ x:α,x∈T.val:=by
    intro T
    have ht:0<T.val.card:=by rw [(mem_triangles.mp T.prop).2.1];decide
    exact card_pos.mp ht
  let pick (T:{T:Finset α // T∈triangles G S}) := Classical.choose (hnonempty T)
  have hpick (T:{T:Finset α // T∈triangles G S}):pick T∈T.val:=Classical.choose_spec (hnonempty T)
  let K:Finset α:=(triangles G S).attach.image pick
  have hKS:K⊆S:=by
    intro x hx
    obtain ⟨T,_,rfl⟩:=mem_image.mp hx
    exact (mem_triangles.mp T.prop).1 (hpick T)
  have hKc:K.card≤triangleCount G S:=by
    have hc:((triangles G S).attach.image pick).card≤(triangles G S).attach.card:=card_image_le
    simpa [K,card_attach,triangles_card] using hc
  refine ⟨K,hKS,hKc,?_⟩
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have hp:(triangles G (S\K)).Nonempty:=card_pos.mp (by simpa [triangles_card] using hpos)
  obtain ⟨T,hT⟩:=hp
  have ht':T∈triangles G S:=triangles_monotone sdiff_subset hT
  let t:{T:Finset α // T∈triangles G S}:=⟨T,ht'⟩
  have hmem:pick t∈K:=mem_image.mpr ⟨t,mem_attach _ _,rfl⟩
  have hm:pick t∈S\K:=(mem_triangles.mp hT).1 (hpick t)
  exact (mem_sdiff.mp hm).2 hmem

/-- Simultaneously remove triangles and every vertex of excessive degree.
The inequality is expressed without division or rounding. -/
theorem prune_triangle_degree {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hU:Uniform 2 G) (S:Finset α) (d:ℕ):
    ∃ J⊆S,triangleCount G J=0∧(∀ v∈J,(neighbors G J v).card≤d)∧
      d*S.card≤d*J.card+d*triangleCount G S+2*edgeCount G S:=by
  classical
  obtain ⟨K,hKS,hKc,hKT⟩:=remove_triangles G S
  let Bad:=S.filter (fun v=>d<(neighbors G S v).card)
  let Drop:=K∪Bad
  let J:=S\Drop
  have hBad:Bad⊆S:=filter_subset _ _
  have hDrop:Drop⊆S:=union_subset hKS hBad
  have hJ:J⊆S:=sdiff_subset
  have hB:d*Bad.card≤2*edgeCount G S:=by
    calc
      _=∑ v∈Bad,d:=by simp [Nat.mul_comm]
      _≤∑v∈Bad,(neighbors G S v).card:=sum_le_sum (fun v hv=>(mem_filter.mp hv).2.le)
      _≤∑v∈S,(neighbors G S v).card:=sum_le_sum_of_subset_of_nonneg hBad (fun _ _ _=>Nat.zero_le _)
      _=_:=neighbor_sum hU S
  have hJsub:J⊆S\K:=by
    intro x hx
    have hh:=mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hh.1,fun hk=>hh.2 (mem_union.mpr (Or.inl hk))⟩
  have hJt:triangleCount G J=0:=by
    have hle:=card_le_card (triangles_monotone (G:=G) hJsub)
    rw [triangles_card,triangles_card,hKT] at hle
    omega
  have hJdeg:∀v∈J,(neighbors G J v).card≤d:=by
    intro v hv
    have h:=mem_sdiff.mp hv
    have hd:v∉Bad:=fun h' => h.2 (mem_union.mpr (Or.inr h'))
    have hde:(neighbors G S v).card≤d:=by
      by_contra! hc
      exact hd (mem_filter.mpr ⟨h.1,hc⟩)
    exact (card_le_card (neighbors_mono G hJ v)).trans hde
  refine ⟨J,hJ,hJt,hJdeg,?_⟩
  have hc:J.card+Drop.card=S.card:=by
    rw [show J=S\Drop by rfl,card_sdiff_of_subset hDrop]
    exact Nat.sub_add_cancel (card_le_card hDrop)
  have hdc:Drop.card≤K.card+Bad.card:=card_union_le _ _
  have hm:=Nat.mul_le_mul_left d hdc
  have hkt:=Nat.mul_le_mul_left d hKc
  nlinarith [hc,hm,hkt,hB]

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.prune_triangle_degree
