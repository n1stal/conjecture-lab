module
public import ESWeakP6Prefix

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- A realization of the ordered two-color hypergraph. The color is
represented by its exact set of vertices having color one. -/
noncomputable def orderedColourGraph {n:ℕ} (r:ℕ) (C:Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((univ:Finset (Fin n)).powersetCard r).filter (fun E=>0<(smallest 3 E∩C).card ∧ (smallest 3 E∩C).card<3)

lemma orderedColour_uniform {n r:ℕ} (C:Finset (Fin n)):Uniform r (orderedColourGraph r C):=by
  intro E hE
  exact (mem_powersetCard.mp (mem_filter.mp hE).1).2

lemma orderedColour_cliqueFree {n r:ℕ} (hr:3≤r) (C:Finset (Fin n)):
    HyperCliqueFree r (r+2) (orderedColourGraph r C):=by
  classical
  intro P hP
  let K:=smallest 5 P
  let W:=P\K
  have hK:K.card=5:=smallest_card (by omega)
  have hKS:K⊆P:=smallest_subset 5 P
  have hW:W.card=r-3:=by rw [show W=P\K by rfl,card_sdiff_of_subset hKS,hP,hK];omega
  have hdis:Disjoint K W:=disjoint_sdiff_self_right
  have hpart:(K∩C).card+(K\C).card=K.card:=card_inter_add_card_sdiff _ _
  have hmono : ∃ T:Finset (Fin n),T⊆K∧T.card=3∧(T⊆C∨Disjoint T C):=by
    by_cases h:3≤(K∩C).card
    · obtain ⟨T,hT,hTc⟩:=exists_subset_card_eq h
      exact ⟨T,hT.trans inter_subset_left,hTc,Or.inl (hT.trans inter_subset_right)⟩
    · obtain ⟨T,hT,hTc⟩:=exists_subset_card_eq (show 3≤(K\C).card by omega)
      refine ⟨T,hT.trans sdiff_subset,hTc,Or.inr ?_⟩
      exact disjoint_of_subset_left hT disjoint_sdiff_self_left
  obtain ⟨T,hTK,hTc,hcol⟩:=hmono
  let E:=T∪W
  have hEc:E.card=r:=by rw [show E=T∪W by rfl,card_union_of_disjoint (disjoint_of_subset_left hTK hdis),hTc,hW];omega
  have hES:E⊆P:=union_subset (hTK.trans hKS) sdiff_subset
  have hs:smallest 3 E=T:=smallest_of_separated subset_union_left hTc (by
    intro x hx y hy
    have hyW:y∈W:=by
      rcases mem_union.mp (mem_sdiff.mp hy).1 with he|he
      · exact ((mem_sdiff.mp hy).2 he).elim
      · exact he
    exact smallest_lt_out (hTK hx) hyW)
  refine ⟨E,hES,hEc,?_⟩
  intro hE
  have hm:0<(smallest 3 E∩C).card ∧ (smallest 3 E∩C).card<3:=(mem_filter.mp hE).2
  rw [hs] at hm
  rcases hcol with h|h
  · rw [inter_eq_left.mpr h,hTc] at hm;omega
  · rw [disjoint_iff_inter_eq_empty.mp h,card_empty] at hm;omega

/-- Exactly six of the eight color assignments on a prescribed triple
are nonmonochromatic; all colors on the remaining points are free. -/
lemma nonmono_colour_count {n:ℕ} {T:Finset (Fin n)} (hT:T.card=3):
    (((univ:Finset (Fin n)).powerset).filter (fun C=>0<(T∩C).card∧(T∩C).card<3)).card=6*2^(n-3):=by
  classical
  let U:Finset (Fin n):=univ\T
  let good:Finset (Finset (Fin n)):=(T.powerset.erase ∅).erase T
  let rest:=U.powerset
  have hgood (C:Finset (Fin n)):C∈good↔C⊆T∧0<C.card∧C.card<3:=by
    change C∈(T.powerset.erase ∅).erase T↔_
    simp only [mem_erase,mem_powerset]
    constructor
    · rintro ⟨hne,hne0,hsub⟩
      refine ⟨hsub,card_pos.mpr (nonempty_iff_ne_empty.mpr hne0),?_⟩
      have h:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
      omega
    · rintro ⟨hsub,hpos,hlt⟩
      refine ⟨?_,nonempty_iff_ne_empty.mp (card_pos.mp hpos),hsub⟩
      rintro rfl;omega
  have hgc:good.card=6:=by
    have hz:(∅:Finset (Fin n))∈T.powerset:=mem_powerset.mpr (empty_subset _)
    have ht:T∈T.powerset.erase ∅:=mem_erase.mpr ⟨by intro he;rw [he,card_empty] at hT;omega,mem_powerset.mpr Subset.rfl⟩
    rw [show good=(T.powerset.erase ∅).erase T by rfl,card_erase_of_mem ht,card_erase_of_mem hz,card_powerset,hT]
    decide
  have hUc:U.card=n-3:=by rw [show U=(univ:Finset (Fin n))\T by rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hT]
  let L:=((univ:Finset (Fin n)).powerset).filter (fun C=>0<(T∩C).card∧(T∩C).card<3)
  have hproject (A D:Finset (Fin n)) (hA:A⊆T) (hD:D⊆U):
      (A∪D)∩T=A ∧ (A∪D)∩U=D:=by
    constructor
    · ext x; simp only [mem_inter,mem_union]
      have hd : x∈D→x∉T:=fun hx=>(mem_sdiff.mp (hD hx)).2
      have ha:x∈A→x∈T:=fun hx=>hA hx
      tauto
    · ext x; simp only [mem_inter,mem_union]
      have ha:x∈A→x∉U:=fun hx hy=>(mem_sdiff.mp hy).2 (hA hx)
      have hd:x∈D→x∈U:=fun hx=>hD hx
      tauto
  have hL:L=(good.product rest).image (fun p=>p.1∪p.2):=by
    ext C
    constructor
    · intro hC
      have hC':= (mem_filter.mp hC).2
      let A:=C∩T
      let D:=C\T
      have hA:A∈good:=(hgood A).mpr ⟨inter_subset_right,by simpa [A,inter_comm] using hC'.1,by simpa [A,inter_comm] using hC'.2⟩
      have hD:D∈rest:=mem_powerset.mpr (sdiff_subset_sdiff_left T (subset_univ C))
      refine mem_image.mpr ⟨(A,D),mem_product.mpr ⟨hA,hD⟩,?_⟩
      change C∩T ∪ C\T=C
      rw [union_comm,sdiff_union_inter]
    · intro hC
      obtain ⟨p,hp,rfl⟩:=mem_image.mp hC
      have hx:=(hgood p.1).mp (mem_product.mp hp).1
      have hy: p.2⊆U:=mem_powerset.mp (mem_product.mp hp).2
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      rw [inter_comm T,(hproject p.1 p.2 hx.1 hy).1]
      exact hx.2
  change L.card=_
  rw [hL,card_image_of_injOn]
  · simp [rest,hgc,hUc]
  · intro p hp q hq he
    have hp':=hproject p.1 p.2 ((hgood p.1).mp (mem_product.mp hp).1).1 (mem_powerset.mp (mem_product.mp hp).2)
    have hq':=hproject q.1 q.2 ((hgood q.1).mp (mem_product.mp hq).1).1 (mem_powerset.mp (mem_product.mp hq).2)
    have h1:=congrArg (fun X:Finset (Fin n)=>X∩T) he
    have h2:=congrArg (fun X:Finset (Fin n)=>X∩U) he
    rw [hp'.1,hq'.1] at h1
    rw [hp'.2,hq'.2] at h2
    exact Prod.ext h1 h2

/-- Finite uniform average over all native colors, no analytic probability
or independent-randomness axiom. -/
theorem exists_large_orderedColour {n r:ℕ} (hr:3≤r) (hn:r≤n):
    ∃ C:Finset (Fin n),3*n.choose r≤4*(orderedColourGraph r C).card:=by
  classical
  let E:Finset (Finset (Fin n)):=(univ:Finset (Fin n)).powersetCard r
  let Cs:Finset (Finset (Fin n)):=(univ:Finset (Fin n)).powerset
  let rel (C A:Finset (Fin n)):Prop:=0<(smallest 3 A∩C).card∧(smallest 3 A∩C).card<3
  have hsum:(∑ C∈Cs,(orderedColourGraph r C).card)=n.choose r*(6*2^(n-3)):=by
    calc
      _=∑ A∈E,(Cs.filter (fun C=>rel C A)).card:=sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=Cs) (t:=E) rel
      _=∑ A∈E,6*2^(n-3):=by
        apply sum_congr rfl
        intro A hA
        have ha:A.card=r:=(mem_powersetCard.mp hA).2
        exact nonmono_colour_count (smallest_card (by omega))
      _=_:=by simp [E,smul_eq_mul]
  have hCs:Cs.card=2^n:=by simp [Cs]
  have hN:Cs.Nonempty:=⟨∅,mem_powerset.mpr (empty_subset _)⟩
  by_contra! h
  have hlt:(∑ C∈Cs,4*(orderedColourGraph r C).card)<∑ C∈Cs,3*n.choose r:=
    sum_lt_sum_of_nonempty hN (fun C _=>h C)
  rw [←mul_sum,hsum,sum_const,smul_eq_mul,hCs,show n=n-3+3 by omega,pow_add] at hlt
  norm_num at hlt
  nlinarith

end ErdosSos1986
#print axioms ErdosSos1986.orderedColour_cliqueFree
#print axioms ErdosSos1986.exists_large_orderedColour
