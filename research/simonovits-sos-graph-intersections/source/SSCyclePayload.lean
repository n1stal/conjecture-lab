module
public import SSCyclePayloadLocal
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- In a complete graph, a repeated incident edge payload forces the entire
payload labeling constant. This is stronger than a Ramsey subfamily selection. -/
private lemma duplicate_constant {α β : Type*} [DecidableEq β] (P:α→α→Finset β)
    (symm:∀i j,P i j=P j i)
    (next:∀i j k,i≠j→i≠k→j≠k→P j k=payloadNext (P i j) (P i k))
    {r a b:α} (hra:r≠a) (hrb:r≠b) (hab:a≠b) (he:P r a=P r b) :
    ∀i j,i≠j→P i j=P r a := by
  have rep (i j k:α) (hij:i≠j) (hik:i≠k) (hjk:j≠k) (hh:P i j=P i k) :
      P j k=P i j := by
    rw [next i j k hij hik hjk,←hh]
    simp [payloadNext]
  have ab := rep r a b hra hrb hab he
  have atR (x:α) (hrx:r≠x) : P r x=P r a := by
    by_cases hax:a=x
    · subst x;rfl
    by_cases hbx:b=x
    · subst x;exact he.symm
    have ax_bx : P a x=P b x := by
      rw [next r a x hra hrx hax,next r b x hrb hrx hbx,he]
    have xax : P x a=P x b := (symm x a).trans (ax_bx.trans (symm b x))
    have hxab := rep x a b (Ne.symm hax) (Ne.symm hbx) hab xax
    have ax : P a r=P a x := (symm a r).trans (ab.symm.trans (hxab.trans (symm x a)))
    exact (rep a r x hra.symm hax hrx ax).trans (symm a r)
  intro i j hij
  by_cases hi:r=i
  · subst i;exact atR j hij
  by_cases hj:r=j
  · subst j;exact (symm i r).trans (atR i hi)
  exact (rep r i j hi hj hij ((atR i hi).trans (atR j hj).symm)).trans (atR i hi)

/-- Unrestricted finite row set. Either every mutual payload is identical or
the rows (apart from the four-row Klein exception) form a witness-color clique. -/
theorem cycle_payload_bound {α:Type*} [Fintype α] {N s:ℕ}
    (pay:α→α→Finset (Fin N)) (col:Edge N→Bool) (b:Bool)
    (hsym:∀i j,pay i j=pay j i)
    (htwo:∀i j,i≠j→(pay i j).card=2)
    (htri:∀i j k,i≠j→i≠k→j≠k→
      pay i j ∪ pay i k=pay i j ∪ pay j k ∧
      pay i j ∪ pay j k=pay i k ∪ pay j k)
    (hcol:∀i j,i≠j→∀x y:Fin N,x≠y→pay i j={x,y}→col (edge x y)=b)
    (hRamsey:∀ C:Finset (Fin N),(∀x∈C,∀y∈C,x≠y→col (edge x y)=b)→C.card≤s) :
    (∃g:Finset (Fin N),∀i j,i≠j→pay i j=g) ∨ Fintype.card α ≤ max 4 s := by
  classical
  by_cases cst : ∃g:Finset (Fin N),∀i j,i≠j→pay i j=g
  · exact Or.inl cst
  right
  by_cases hsmall:Fintype.card α≤4
  · exact hsmall.trans (le_max_left _ _)
  have next (i j k:α) (ij:i≠j) (ik:i≠k) (jk:j≠k) :
      pay j k=payloadNext (pay i j) (pay i k) :=
    payload_next_eq (htwo _ _ ij) (htwo _ _ ik) (htwo _ _ jk)
      (htri i j k ij ik jk).1 (htri i j k ij ik jk).2
  have distinct (r i j:α) (ri:r≠i) (rj:r≠j) (ij:i≠j) : pay r i≠pay r j :=
    fun he=>cst ⟨_,duplicate_constant pay hsym next ri rj ij he⟩
  have centers (r:α) : ∃v:Fin N,∀i:α,r≠i→v∈pay r i := by
    let S := (univ : Finset α).erase r
    let E := S.image (pay r)
    have sinj : Set.InjOn (pay r) S := by
      intro i hi j hj eq
      by_contra ij
      exact distinct r i j (mem_erase.mp hi).1.symm (mem_erase.mp hj).1.symm ij eq
    have hs : 4≤E.card := by
      have H : E.card=S.card := Finset.card_image_of_injOn sinj
      have Hr := Finset.card_erase_add_one (s:=univ) (a:=r) (mem_univ _)
      simp only [card_univ] at Hr
      change 4 ≤ _ at ⊢
      dsimp [S] at H
      omega
    have h2 (A) (hA:A∈E) : A.card=2 := by
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hA
      exact htwo r i (mem_erase.mp hi).1.symm
    have hm (A) (hA:A∈E) (B) (hB:B∈E) : ∃v,v∈A ∧ v∈B := by
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hA
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hB
      have ri := (mem_erase.mp hi).1.symm
      have rj := (mem_erase.mp hj).1.symm
      by_cases ij:i=j
      · subst j
        obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [htwo r i ri];decide : 0<(pay r i).card)
        exact ⟨u,hu,hu⟩
      · obtain h|⟨u,v,w,_,_,_,h1,h2,_⟩ :=
          payload_triangle (htwo r i ri) (htwo r j rj) (htwo i j ij)
            (htri _ _ _ ri rj ij).1 (htri _ _ _ ri rj ij).2
        · exact (distinct r i j ri rj ij h.1).elim
        · exact ⟨u,by simp [h1],by simp [h2]⟩
    obtain ⟨v,hv⟩ := many_payloads_star E hs h2 hm
    refine ⟨v,fun i hi=>hv _ (mem_image.mpr ⟨i,mem_erase.mpr ⟨hi.symm,mem_univ _⟩,rfl⟩)⟩
  choose f hf using centers
  have fi : Function.Injective f := by
    intro i j eq
    by_contra ij
    have lt : ({i,j}:Finset α).card < (univ : Finset α).card := by simp [ij];omega
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card lt
    have ki : k≠i := by rintro rfl;exact hk (by simp)
    have kj : k≠j := by rintro rfl;exact hk (by simp)
    obtain h|⟨u,v,w,huv,huw,hvw,hm,hn,ho⟩ :=
      payload_triangle (htwo i j ij) (htwo i k ki.symm) (htwo j k kj.symm)
        (htri _ _ _ ij ki.symm kj.symm).1 (htri _ _ _ ij ki.symm kj.symm).2
    · exact distinct i j k ij ki.symm kj.symm h.1
    · have h1:=hf i j ij
      have h2:=hf i k ki.symm
      have h3:=hf j k kj.symm
      rw [←eq] at h3
      simp only [hm,hn,ho,mem_insert,mem_singleton] at h1 h2 h3
      grind
  let C:= (univ : Finset α).image f
  have hc : C.card=Fintype.card α := by simp [C,Finset.card_image_of_injective _ fi]
  have hmono : ∀x∈C,∀y∈C,x≠y→col (edge x y)=b := by
    rintro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have ij : i≠j := by rintro rfl;exact hxy rfl
    apply hcol i j ij _ _ hxy
    apply payload_pair (htwo _ _ ij) (hf i j ij) _ hxy
    rw [hsym i j]
    exact hf j i ij.symm
  exact (le_of_eq hc.symm).trans ((hRamsey C hmono).trans (le_max_right _ _))

end SSGraphIntersections.UnionCounterexample
