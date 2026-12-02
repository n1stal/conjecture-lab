module
public import Basic
@[expose] public section
open Finset
namespace BuiltSets
variable {L:Type} [Lattice L] [OrderBot L] [DecidableEq L]
variable {G:Finset L}

theorem flag_antichain_factors (hG:Building G) (hflag:Flag G) (S:Finset L)
    (hS:S⊆G) (hanti:∀u∈S,∀v∈S,u≠v→¬u≤v)
    (hpair:∀u∈S,∀v∈S,u≠v→u⊔v∉G):
    factors G (S.sup id)=S :=by
  classical
  let x:=S.sup id
  let F:=factors G x
  have hF:Decomp x F:=hG.2 x
  have hsle:∀s∈S,s≤x:=fun s hs=>le_sup (f:=id) hs
  have hfS: F⊆S :=by
    intro f hf
    let U:=S.filter (fun s=>s≤f)
    have hprod:f=U.sup id :=by
      have he:=decomp_project_sup hF S id hsle f hf
      have hsc:(S.sup id)⊓f=f:=inf_eq_right.mpr (factor_le hf)
      rw [hsc] at he
      apply le_antisymm
      · rw [he]
        apply Finset.sup_le
        intro s hs
        change s⊓f≤U.sup id
        by_cases hsF:s≤f
        · rw [inf_eq_left.mpr hsF]
          exact le_sup (f:=id) (mem_filter.mpr ⟨hs,hsF⟩)
        · obtain ⟨g,hg,hsg⟩:=exists_factor_above (hS hs) (hsle s hs)
          have hne:g≠f:=fun h=>hsF (h ▸ hsg)
          have hd:=decomp_pair_disjoint hF hg hf hne
          exact (inf_le_inf_right f hsg).trans (hd ▸ bot_le)
      · exact Finset.sup_le (fun s hs=>(mem_filter.mp hs).2)
    have hU:U.Nonempty :=by
      by_contra hn
      have he:U=∅:=not_nonempty_iff_eq_empty.mp hn
      have hbot:f=⊥:=by rw [hprod,he,sup_empty]
      exact factor_ne_bot hG.1 hf hbot
    have hUs:U⊆S :=filter_subset _ _
    have hsmall:¬2≤U.card :=by
      intro h2
      have hv:U.sup id∈G:=hprod ▸ factor_mem hf
      obtain ⟨u,hu,v,hv,huv,hjoin⟩:=hflag U (hUs.trans hS)
        (fun u hu v hv=>hanti u (hUs hu) v (hUs hv)) h2 hv
      exact hpair u (hUs hu) v (hUs hv) huv hjoin
    obtain ⟨s,hs⟩:=card_eq_one.mp (by have:=hU.card_pos;omega : U.card=1)
    have hfs:f=s:=by rw [hprod,hs,sup_singleton];rfl
    have hsu:s∈U:=hs ▸ mem_singleton_self s
    exact hfs.symm ▸ hUs hsu
  apply Subset.antisymm hfS
  intro s hs
  obtain ⟨f,hf,hsf⟩:=exists_factor_above (hS hs) (hsle s hs)
  by_cases he:s=f
  · exact he.symm ▸ hf
  · exact (hanti s hs f (hfS hf) he hsf).elim

omit [DecidableEq L] in
theorem cross_join {J:Finset L} (hJ:OverlapClosed J) {s t u v:L}
    (hs:s∈J) (ht:t∈J) (hu:u≤s) (hv:v≤t)
    (hu0:u≠⊥) (hv0:v≠⊥) (h:u⊔v∈J):s⊔t∈J :=by
  have hm1:s⊓(u⊔v)≠⊥:=fun hz=>hu0 (le_bot_iff.mp (hz ▸ le_inf hu le_sup_left))
  have hj1:=hJ s hs (u⊔v) h hm1
  have he:s⊔(u⊔v)=s⊔v:=by rw [←sup_assoc,sup_eq_left.mpr hu]
  rw [he] at hj1
  have hm2:(s⊔v)⊓t≠⊥:=fun hz=>hv0 (le_bot_iff.mp (hz ▸ le_inf le_sup_right hv))
  have hj2:=hJ (s⊔v) hj1 t ht hm2
  rw [sup_assoc,sup_eq_right.mpr hv] at hj2
  exact hj2

/-- Refine a pairwise incompatible J-antichain into factors of a smaller flag building set. -/
theorem flag_refine {J:Finset L} (hG:Building G) (hflag:Flag G) (hGH:G⊆J)
    (hJ:OverlapClosed J) (S:Finset L) (hS:S⊆J)
    (hpair:∀u∈S,∀v∈S,u≠v→u⊔v∉J) :
    ∀ g∈G,g≤S.sup id→∃ s∈S,g≤s :=by
  classical
  let T:=G.filter (fun t=>∃ s∈S,t∈factors G s)
  have memT (t:L):t∈T ↔ ∃s∈S,t∈factors G s :=by
    rw [mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨by obtain ⟨s,hs,ht⟩:=h;exact factor_mem ht,h⟩⟩
  have hT:T⊆G:=by
    intro t ht
    obtain ⟨s,hs,ht⟩:=(memT _).mp ht
    exact factor_mem ht
  have hSp:∀s∈S,∀r∈S,s≠r→s⊓r=⊥:=by
    intro s hs r hr hne
    by_contra h
    exact hpair s hs r hr hne (hJ s (hS hs) r (hS hr) h)
  have hTanti:∀u∈T,∀v∈T,u≠v→¬u≤v:=by
    intro u hu v hv huv hle
    obtain ⟨s,hs,hus⟩:=(memT _).mp hu
    obtain ⟨r,hr,hvr⟩:=(memT _).mp hv
    by_cases he:s=r
    · subst r
      exact factor_anti u v hus hvr huv hle
    · have hbot:u≤⊥:=by rw [←hSp s hs r hr he];exact le_inf (factor_le hus) (hle.trans (factor_le hvr))
      exact factor_ne_bot hG.1 hus (le_bot_iff.mp hbot)
  have hTpair:∀u∈T,∀v∈T,u≠v→u⊔v∉G:=by
    intro u hu v hv hne hjoin
    obtain ⟨s,hs,hus⟩:=(memT _).mp hu
    obtain ⟨r,hr,hvr⟩:=(memT _).mp hv
    by_cases he:s=r
    · subst r
      have h:=factor_max hus hjoin le_sup_left (sup_le (factor_le hus) (factor_le hvr))
      exact factor_anti v u hvr hus (Ne.symm hne) (h ▸ le_sup_right)
    · exact hpair s hs r hr he (cross_join hJ (hS hs) (hS hr)
        (factor_le hus) (factor_le hvr) (factor_ne_bot hG.1 hus) (factor_ne_bot hG.1 hvr) (hGH hjoin))
  have hsupp:T.sup id=S.sup id:=by
    apply le_antisymm
    · apply Finset.sup_le; intro t ht
      obtain ⟨s,hs,ht⟩:=(memT _).mp ht
      exact (factor_le ht).trans (le_sup (f:=id) hs)
    · apply Finset.sup_le; intro s hs
      calc
        s = (factors G s).sup id := (decomp_total (hG.2 s)).symm
        _ ≤ T.sup id :=by
          apply Finset.sup_le; intro t ht
          exact le_sup (f:=id) ((memT _).mpr ⟨s,hs,ht⟩)
  intro g hg hle
  rw [←hsupp] at hle
  obtain ⟨t,ht,hgt⟩:=exists_factor_above hg hle
  rw [flag_antichain_factors hG hflag T hT hTanti hTpair] at ht
  obtain ⟨s,hs,ht⟩:=(memT _).mp ht
  exact ⟨s,hs,hgt.trans (factor_le ht)⟩

end BuiltSets
