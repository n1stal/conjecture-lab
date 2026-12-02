module
public import Model
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Preorder.Finite
@[expose] public section
namespace BuiltSets
open Finset
variable {L:Type} [Lattice L] [OrderBot L] [DecidableEq L]
variable {G F:Finset L} {x y z:L}

omit [OrderBot L] in
theorem mem_factors : y∈factors G x ↔ y∈G ∧ y≤x ∧ ∀z∈G,y≤z→z≤x→z=y := by
  classical simp [factors]
omit [OrderBot L] in
theorem factor_le (hy:y∈factors G x):y≤x :=(mem_factors.mp hy).2.1
omit [OrderBot L] in
theorem factor_mem (hy:y∈factors G x):y∈G :=(mem_factors.mp hy).1
theorem factor_ne_bot (hG:⊥∉G) (hy:y∈factors G x):y≠⊥ :=fun h=>hG (h ▸ factor_mem hy)
omit [OrderBot L] in
theorem factor_max (hy:y∈factors G x) (hz:z∈G) (hyz:y≤z) (hzx:z≤x) :z=y :=
  (mem_factors.mp hy).2.2 z hz hyz hzx
omit [OrderBot L] in
theorem factor_anti (u v:L) (hu:u∈factors G x) (hv:v∈factors G x) (hne:u≠v):¬u≤v :=
  fun huv=>hne (factor_max hu (factor_mem hv) huv (factor_le hv)).symm

omit [OrderBot L] in
theorem exists_factor_above (hy:y∈G) (hyx:y≤x): ∃ f∈factors G x,y≤f :=by
  classical
  let S:=G.filter (fun z=>y≤z ∧ z≤x)
  have hS:S.Nonempty:=⟨y,mem_filter.mpr ⟨hy,le_rfl,hyx⟩⟩
  obtain ⟨f,hf⟩:=S.exists_maximal hS
  have hfm:=mem_filter.mp hf.1
  refine ⟨f,mem_factors.mpr ⟨hfm.1,hfm.2.2,?_⟩,hfm.2.1⟩
  intro z hz hfz hzx
  have hzS:z∈S:=mem_filter.mpr ⟨hz,hfm.2.1.trans hfz,hzx⟩
  exact le_antisymm (hf.2 hzS hfz) hfz

omit [DecidableEq L] in
theorem decomp_total (h:Decomp x F):F.sup id=x :=by
  rw [←h.2.1 x le_rfl]
  apply sup_congr rfl
  intro f hf
  exact (inf_eq_right.mpr (h.1 f hf)).symm

theorem decomp_pair_disjoint (h:Decomp x F) {a b:L} (ha:a∈F) (hb:b∈F) (hab:a≠b):a⊓b=⊥ :=by
  classical
  let p:L→L:=fun z=>if z=a then a else ⊥
  have hp:∀z∈F,p z≤z :=by
    intro z hz; unfold p; split_ifs with hz' <;> simp [hz']
  have hs:F.sup p=a :=by
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz; unfold p; split_ifs <;> simp
    · have hh:=le_sup (f:=p) ha
      simpa [p] using hh
  have he:=h.2.2 p hp b hb
  rw [hs] at he
  simpa [p,Ne.symm hab] using he

theorem building_overlap (hG:Building G):OverlapClosed G :=by
  intro a ha b hb hab
  by_contra h
  obtain ⟨u,hu,hau⟩:=exists_factor_above ha (le_sup_left : a≤a⊔b)
  obtain ⟨v,hv,hbv⟩:=exists_factor_above hb (le_sup_right : b≤a⊔b)
  have hne:u≠v :=by
    intro he
    have hEq:a⊔b=u:=le_antisymm (sup_le hau (he ▸ hbv)) (factor_le hu)
    exact h (hEq.symm ▸ factor_mem hu)
  apply hab
  have hd:=decomp_pair_disjoint (hG.2 (a⊔b)) hu hv hne
  exact le_bot_iff.mp ((inf_le_inf hau hbv).trans (le_of_eq hd))

omit [DecidableEq L] in
theorem decomp_project_sup (h:Decomp x F) {ι:Type} (S:Finset ι) (w:ι→L)
    (hw:∀i∈S,w i≤x) (f:L) (hf:f∈F):
    (S.sup w)⊓f=S.sup (fun i=>w i⊓f) :=by
  let p:L→L:=fun g=>S.sup (fun i=>w i⊓g)
  have hp:∀g∈F,p g≤g :=fun g hg=>Finset.sup_le (fun i hi=>inf_le_right)
  have he:F.sup p=S.sup w :=by
    apply le_antisymm
    · apply Finset.sup_le; intro g hg
      apply Finset.sup_le; intro i hi
      exact inf_le_left.trans (le_sup hi)
    · apply Finset.sup_le; intro i hi
      rw [←h.2.1 (w i) (hw i hi)]
      apply Finset.sup_le; intro g hg
      exact (le_sup (f:=fun i=>w i⊓g) hi).trans (le_sup (f:=p) hg)
  rw [←he,h.2.2 p hp f hf]

/-- Any overlap-closed enlargement of a building set is again a building set. -/
theorem building_extension {H:Finset L} (hG:Building G) (hGH:G⊆H)
    (hH0:⊥∉H) (hH:OverlapClosed H):Building H :=by
  refine ⟨hH0,fun x=>?_⟩
  let T:=factors G x
  let S:=factors H x
  have hT:Decomp x T:=hG.2 x
  have hSle:∀s∈S,s≤x :=fun s hs=>factor_le hs
  have hSdis:∀s∈S,∀r∈S,s≠r→s⊓r=⊥ :=by
    intro s hs r hr hne
    by_contra h
    have hjoin:=hH s (factor_mem hs) r (factor_mem hr) h
    have hm:=factor_max hs hjoin le_sup_left (sup_le (hSle s hs) (hSle r hr))
    exact factor_anti r s hr hs hne.symm (hm ▸ le_sup_right)
  have hcover:∀ t∈T,∃ s∈S,t≤s :=fun t ht=>
    exists_factor_above (hGH (factor_mem ht)) (factor_le ht)
  have hone:∀ z≤x,S.sup (fun s=>z⊓s)=z :=by
    intro z hz
    apply le_antisymm (Finset.sup_le (fun s hs=>inf_le_left))
    calc
      z = T.sup (fun t=>z⊓t) := (hT.2.1 z hz).symm
      _ ≤ S.sup (fun s=>z⊓s) := by
        apply Finset.sup_le
        intro t ht
        obtain ⟨s,hs,hts⟩:=hcover t ht
        exact (inf_le_inf_left z hts).trans (le_sup (f:=fun s=>z⊓s) hs)
  refine ⟨hSle,hone,?_⟩
  intro p hp s hs
  have hpx:∀r∈S,p r≤x :=fun r hr=>(hp r hr).trans (hSle r hr)
  have hsumx:S.sup p≤x:=Finset.sup_le hpx
  apply le_antisymm
  · let z: L:=(S.sup p)⊓s
    change z≤p s
    conv_lhs => rw [←hT.2.1 z (inf_le_left.trans hsumx)]
    apply Finset.sup_le
    intro t ht
    obtain ⟨r,hr,htr⟩:=hcover t ht
    by_cases hrs:r=s
    · subst r
      have he:=decomp_project_sup hT S p hpx t ht
      have hpt:S.sup (fun i=>p i⊓t)≤p s :=by
        apply Finset.sup_le
        intro i hi
        by_cases his:i=s
        · subst i; exact inf_le_left
        · have hd:=hSdis i hi s hs his
          exact (inf_le_inf (hp i hi) htr).trans (hd ▸ bot_le)
      calc
        z⊓t ≤ (S.sup p)⊓t := inf_le_inf_right t inf_le_left
        _ = S.sup (fun i=>p i⊓t) :=he
        _ ≤ p s :=hpt
    · have hd:=hSdis s hs r hr (Ne.symm hrs)
      exact (inf_le_inf (inf_le_right : z≤s) htr).trans (hd ▸ bot_le)
  · exact le_inf (le_sup (f:=p) hs) (hp s hs)

end BuiltSets
