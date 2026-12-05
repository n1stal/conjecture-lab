module
public import SSUnionTemplatePacking

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

lemma template_large_unique {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hs:0<s) (hd:DensityTemplate N s A)
    {col:Edge N→Bool} {b:Bool} {F:Finset (Finset (Fin s))}
    (hF:MonoLabelFamily A col b F) :
    (F.filter (fun B=>85*s≤100*B.card)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro B hB D hD
  by_contra hne
  obtain ⟨i,j,hij,_,he⟩:=hF B (mem_filter.mp hB).1 D (mem_filter.mp hD).1 hne
  have hlargeB:85*s≤100*B.card := (mem_filter.mp hB).2
  have hlargeD:85*s≤100*D.card := (mem_filter.mp hD).2
  have hupper:100*(label A i j).card≤26*s := (hd.pair i j hij).2
  have hu : (B∪D).card≤s := by simpa using Finset.card_le_univ (B∪D)
  have hh:=Finset.card_union_add_card_inter B D
  rw [he] at hh
  omega

lemma template_low_degree_count {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hs:0<s) (hd:DensityTemplate N s A)
    {col:Edge N→Bool} {b:Bool} {F:Finset (Finset (Fin s))}
    (hF:MonoLabelFamily A col b F) {B:Finset (Fin s)} (hB:B∈F)
    (hsmall:100*B.card<85*s) (hdeg:∀i,deg (witnessGraph A B) i≤7) :
    F.card≤100*(s+1) := by
  classical
  let J:=witnessGraph A B
  have hJ:=low_degree_witness_bound hd hsmall hdeg
  let C (e:Edge N):=F.filter (fun D=>labelEdge A e⊆D)
  have hsub:F.erase B⊆J.biUnion C := by
    intro D hD
    obtain ⟨hne,hDF⟩:=mem_erase.mp hD
    obtain ⟨i,j,hij,_,he⟩:=hF B hB D hDF hne.symm
    have hkey:edge i j∈J:=witness_contains_label hij (by rw [←he];exact inter_subset_left)
    refine mem_biUnion.mpr ⟨edge i j,hkey,mem_filter.mpr ⟨hDF,?_⟩⟩
    rw [labelEdge_edge,←he]
    exact inter_subset_right
  have hcount:(F.erase B).card≤∑e∈J,(C e).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum:(∑e∈J,(C e).card)≤J.card*(s+1) := by
    calc
      _ ≤ ∑ _e∈J,(s+1) := by
        apply Finset.sum_le_sum
        intro e he
        exact label_fiber_bound hs hd hF ((mem_witnessGraph.mp he).1.ne)
      _ = _ := by simp
  have hprod:J.card*(s+1)≤98*(s+1) := Nat.mul_le_mul_right _ hJ
  rw [card_erase_of_mem hB] at hcount
  omega

lemma template_heavy_center {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hd:DensityTemplate N s A) {B:Finset (Fin s)} (i:Fin N)
    (hdeg:8≤deg (witnessGraph A B) i) :
    100*((A i)\B).card≤s := by
  classical
  obtain ⟨T,hT,hc⟩:=Finset.exists_subset_card_eq hdeg
  have hnot:i∉T := by
    intro hi
    exact (adj_irrefl _ _) (mem_neighbors.mp (hT hi))
  have hstar:=hd.star i T hc hnot
  have hsub:T.biUnion (label A i)⊆B := by
    intro v hv
    obtain ⟨j,hj,hv⟩:=mem_biUnion.mp hv
    have hE:edge i j∈witnessGraph A B := (mem_neighbors.mp (hT hj)).2
    have hh:labelEdge A (edge i j)⊆B := (mem_witnessGraph.mp hE).2
    rw [labelEdge_edge] at hh
    exact hh hv
  have hs : A i\B⊆A i\(T.biUnion (label A i)) := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
      fun he=>(mem_sdiff.mp hx).2 (hsub he)⟩
  have hcard:=Finset.card_le_card hs
  omega

/-- Two almost contained witness rows put nearly their full common label
in the actual B∩D. The exact 2%-loss here is uniform. -/
lemma template_omission_union {N s:ℕ} {A:Fin N→Finset (Fin s)}
    {B D:Finset (Fin s)} {i j:Fin N}
    (hB:100*((A i)\B).card≤s) (hD:100*((A j)\D).card≤s) :
    100*((label A i j)\(B∩D)).card≤2*s := by
  have hsub:label A i j\(B∩D)⊆(A i\B)∪(A j\D) := by
    intro x hx
    obtain ⟨hxL,hxi⟩:=mem_sdiff.mp hx
    obtain ⟨hxi₁,hxi₂⟩:=mem_inter.mp hxL
    by_cases hxB:x∈B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxi₂,fun hxD=>hxi (mem_inter.mpr ⟨hxB,hxD⟩)⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxi₁,hxB⟩)
  have hcard:((label A i j)\(B∩D)).card≤((A i)\B).card+((A j)\D).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma template_centers_compare {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hs:0<s) (hd:DensityTemplate N s A)
    {col:Edge N→Bool} {b:Bool} {F:Finset (Finset (Fin s))}
    (hF:MonoLabelFamily A col b F) {B D:Finset (Fin s)}
    (hB:B∈F) (hD:D∈F) (hne:B≠D) {i j:Fin N}
    (hBi:100*((A i)\B).card≤s) (hDj:100*((A j)\D).card≤s) :
    i≠j ∧ col (edge i j)=b := by
  obtain ⟨u,v,huv,hcol,he⟩:=hF B hB D hD hne
  have hsmall:100*((label A i j)\(B∩D)).card≤2*s :=
    template_omission_union hBi hDj
  have hledger:=Finset.card_sdiff_add_card_inter (label A i j) (B∩D)
  have hupper:100*(B∩D).card≤26*s := by rw [he];exact (hd.pair u v huv).2
  have hi:j≠i := by
    intro hji
    subst j
    have hrow := (hd.row i).1
    have hlabel : label A i i=A i := Finset.inter_self _
    rw [hlabel] at hsmall hledger
    have hh : (A i∩(B∩D)).card≤(B∩D).card := Finset.card_le_card inter_subset_right
    omega
  have hij : i≠j := hi.symm
  have hlow:24*s≤100*(label A i j).card := (hd.pair i j hij).1
  have hlarge:22*s≤100*((label A i j)∩(B∩D)).card := by omega
  have hkey:edge i j=edge u v := by
    by_contra hh
    have hbad:=hd.overlap i j u v hij huv hh
    rw [←he] at hbad
    omega
  exact ⟨hij,by rwa [hkey]⟩

/-- The finite template upper bound applies to every family of arbitrary
subsets, not just subfamilies of the originally sampled witness rows. -/
theorem template_family_bound {N s:ℕ} {A:Fin N→Finset (Fin s)}
    (hs:2≤s) (hd:DensityTemplate N s A) (col:Edge N→Bool) (b:Bool)
    (hRamsey:∀ C:Finset (Fin N),
      (∀ i∈C,∀j∈C,i≠j→col (edge i j)=b)→C.card≤s)
    (F:Finset (Finset (Fin s))) (hF:MonoLabelFamily A col b F) :
    F.card≤100*(s+1) := by
  classical
  have hsp:0<s:=by omega
  by_contra hbig
  let C:=F.filter (fun B=>100*B.card<85*s)
  have hcent : ∀B∈C,∃i:Fin N,100*((A i)\B).card≤s := by
    intro B hB
    have hBF : B∈F := (mem_filter.mp hB).1
    have hsmall : 100*B.card<85*s := (mem_filter.mp hB).2
    have hh:∃i:Fin N,8≤deg (witnessGraph A B) i := by
      by_contra hno
      have hlow:∀i:Fin N,deg (witnessGraph A B) i≤7 := by
        intro i
        by_contra hh
        exact hno ⟨i,by omega⟩
      exact hbig (template_low_degree_count hsp hd hF hBF hsmall hlow)
    obtain ⟨i,hi⟩:=hh
    exact ⟨i,template_heavy_center hd i hi⟩
  choose key hkey using hcent
  let f:C→Fin N:=fun B=>key B.1 B.2
  have hp : ∀ B D:C,B≠D→f B≠f D ∧ col (edge (f B) (f D))=b := by
    intro B D hne
    exact template_centers_compare hsp hd hF
      ((mem_filter.mp B.2).1) ((mem_filter.mp D.2).1)
      (fun he=>hne (Subtype.ext he)) (hkey B.1 B.2) (hkey D.1 D.2)
  have hf:Function.Injective f := by
    intro B D he
    by_contra hne
    exact (hp B D hne).1 he
  let W:Finset (Fin N):=univ.image f
  have hRam:W.card≤s := by
    apply hRamsey W
    intro i hi j hj hne
    obtain ⟨B,_,rfl⟩:=mem_image.mp hi
    obtain ⟨D,_,rfl⟩:=mem_image.mp hj
    exact (hp B D (fun he=>hne (congrArg f he))).2
  have hw:W.card=C.card := by
    dsimp [W]
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hC:C.card≤s := hw ▸ hRam
  have hL:=template_large_unique hsp hd hF
  let L:=F.filter (fun B=>85*s≤100*B.card)
  change L.card≤1 at hL
  have hsum:C.card+L.card=F.card := by
    have hh:=Finset.card_filter_add_card_filter_not (s:=F)
      (fun B=>100*B.card<85*s)
    simpa [C,L,not_lt] using hh
  omega

end SSGraphIntersections.UnionCounterexample

#print axioms SSGraphIntersections.UnionCounterexample.template_family_bound
