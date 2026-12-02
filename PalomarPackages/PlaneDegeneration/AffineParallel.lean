module
public import AffineGeometry
@[expose] public section
namespace PlaneDeg.Plane
open Finset
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) (i : L) (c : P → Fin 3)

lemma line_color_imp (hc:G.rainbowFree (some i) c) {p:L} {x y z:P}
    (hx:x∈G.slice (some i) p) (hy:y∈G.slice (some i) p) (hz:z∈G.slice (some i) p)
    (hn:c x≠c y) : c z=c x ∨ c z=c y := by
  rcases hc p (G.inactive_no_mem hx) x hx y hy z hz with h|h|h
  · exact (hn h).elim
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma no_third_color (hc:G.rainbowFree (some i) c) {l:L} {a b e:Fin 3}
    (hab:a≠b) (hae:a≠e) (hbe:b≠e) (hp:G.pairPalette i c l a b) :
    ¬G.hasColor i c l e := by
  rintro ⟨x,hx,hxe⟩
  rcases G.affine_pair_colors i c hc hab hp x hx with h|h
  · exact hae (h.symm.trans hxe)
  · exact hbe (h.symm.trans hxe)

def subColor (l:L) (a:Fin 3) : Finset ↥(G.slice (some i) l) :=
  univ.filter fun x => c x.val=a

lemma projection_subset (hc:G.rainbowFree (some i) c)
    {l m:L} {a b k:Fin 3} (hab:a≠b) (hak:a≠k) (hbk:b≠k)
    (_hpl:G.pairPalette i c l a b) (hpm:G.pairPalette i c m a k)
    (z:P) (hzb:c z=b) (e:↥(G.slice (some i) l) ≃ ↥(G.slice (some i) m))
    (he:∀ x,∃ p:L,x.val∈G.slice (some i) p ∧ z∈G.slice (some i) p ∧ (e x).val∈G.slice (some i) p) :
    (G.subColor i c l a).map e.toEmbedding ⊆ G.subColor i c m a := by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hy
  have hxa:c x.val=a := (Finset.mem_filter.mp hx).2
  obtain ⟨p,hxp,hzp,hyp⟩:=he x
  have hp:=G.line_color_imp i c hc hxp hzp hyp (by rw [hxa,hzb];exact hab)
  have hm:=G.affine_pair_colors i c hc hak hpm (e x).val (e x).property
  rw [hxa,hzb] at hp
  simp only [subColor,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases hp with h|h
  · exact h
  · rcases hm with ha|hk
    · exact ha
    · exact (hbk (h.symm.trans hk)).elim

lemma projection_reverse_subset (hc:G.rainbowFree (some i) c)
    {l m:L} {a b k:Fin 3} (hab:a≠b) (hak:a≠k) (hbk:b≠k)
    (hpl:G.pairPalette i c l a b) (hpm:G.pairPalette i c m a k)
    (z:P) (hzk:c z=k) (e:↥(G.slice (some i) l) ≃ ↥(G.slice (some i) m))
    (he:∀ x,∃ p:L,x.val∈G.slice (some i) p ∧ z∈G.slice (some i) p ∧ (e x).val∈G.slice (some i) p) :
    (G.subColor i c m a).map e.symm.toEmbedding ⊆ G.subColor i c l a := by
  apply G.projection_subset i c hc hak hab hbk.symm hpm hpl z hzk e.symm
  intro y
  obtain ⟨p,hxp,hzp,hyp⟩:=he (e.symm y)
  exact ⟨p,by simpa using hyp,hzp,hxp⟩

lemma projection_exact (hc:G.rainbowFree (some i) c)
    {l m:L} {a b k:Fin 3} (hab:a≠b) (hak:a≠k) (hbk:b≠k)
    (hpl:G.pairPalette i c l a b) (hpm:G.pairPalette i c m a k)
    (hcard:(G.subColor i c l a).card=(G.subColor i c m a).card)
    (z:P) (hzc:c z=b ∨ c z=k) (e:↥(G.slice (some i) l) ≃ ↥(G.slice (some i) m))
    (he:∀ x,∃ p:L,x.val∈G.slice (some i) p ∧ z∈G.slice (some i) p ∧ (e x).val∈G.slice (some i) p) :
    ∀ x:↥(G.slice (some i) l), c x.val=a → c (e x).val=a := by
  intro x hxa
  rcases hzc with hzb|hzk
  · have hs:=G.projection_subset i c hc hab hak hbk hpl hpm z hzb e he
    exact (Finset.mem_filter.mp (hs (Finset.mem_map.mpr ⟨x,by simp [subColor,hxa],rfl⟩))).2
  · have hs:=G.projection_reverse_subset i c hc hab hak hbk hpl hpm z hzk e he
    have hEq:(G.subColor i c m a).map e.symm.toEmbedding=G.subColor i c l a := by
      apply Finset.eq_of_subset_of_card_le hs
      rw [Finset.card_map,hcard]
    have hx:x∈(G.subColor i c m a).map e.symm.toEmbedding:=by rw [hEq];simp [subColor,hxa]
    obtain ⟨y,hy,heq⟩:=Finset.mem_map.mp hx
    have hyx:e.symm y=x:=heq
    have hyx':y=e x:=by rw [←hyx,e.apply_symm_apply]
    exact hyx' ▸ (Finset.mem_filter.mp hy).2

lemma no_three_parallel_palettes (hc:G.rainbowFree (some i) c)
    {d:P} (hd:d∈G.pts i) {l m n:L}
    (hl:l∈G.dirLines i d) (hm:m∈G.dirLines i d) (hn:n∈G.dirLines i d)
    {a b k:Fin 3} (hab:a≠b) (hak:a≠k) (hbk:b≠k)
    (hpl:G.pairPalette i c l a b) (hpm:G.pairPalette i c m a k)
    (hpn:G.pairPalette i c n b k) : False := by
  classical
  have hlm:l≠m := fun h=>(G.no_third_color i c hc hab hak hbk hpl) (h ▸ hpm.2)
  have hln:l≠n := fun h=>(G.no_third_color i c hc hab hak hbk hpl) (h ▸ hpn.2)
  have hmn:m≠n := fun h=>(G.no_third_color i c hc hak hab hbk.symm hpm) (h ▸ hpn.1)
  have hproj : ∀ z∈G.slice (some i) n,∃ e : ↥(G.slice (some i) l) ≃ ↥(G.slice (some i) m),
      ∀ x,∃ p:L,x.val∈G.slice (some i) p ∧ z∈G.slice (some i) p ∧ (e x).val∈G.slice (some i) p := by
    intro z hz
    apply G.affine_projection i hd hl hm hlm z (G.slice_sub hz)
    · intro h
      exact hln (G.dir_unique i hd hl hn h hz)
    · intro h
      exact hmn (G.dir_unique i hd hm hn h hz)
  obtain ⟨zb,hzb,hcb⟩:=hpn.1
  obtain ⟨zk,hzk,hck⟩:=hpn.2
  obtain ⟨eb,heb⟩:=hproj zb hzb
  obtain ⟨ek,hek⟩:=hproj zk hzk
  have hle:=Finset.card_le_card (G.projection_subset i c hc hab hak hbk hpl hpm zb hcb eb heb)
  have hge:=Finset.card_le_card (G.projection_reverse_subset i c hc hab hak hbk hpl hpm zk hck ek hek)
  rw [Finset.card_map] at hle hge
  have hcard:=le_antisymm hle hge
  obtain ⟨x,hx,hxa⟩:=hpl.1
  obtain ⟨y,hy,hyk⟩:=hpm.2
  have hxy:x≠y:=fun h=>hak (hxa.symm.trans (h ▸ hyk))
  obtain ⟨p,hp,hxp,hyp⟩:=G.join_slice (G.slice_sub hx) (G.slice_sub hy) hxy
  have hdp:d∉G.pts p:=by
    intro hdp
    have hmem:p∈G.dirLines i d:=(G.mem_dirLines i).mpr ⟨(active_some i p).mp hp,hdp⟩
    have he1:=G.dir_unique i hd hmem hl hxp hx
    have he2:=G.dir_unique i hd hmem hm hyp hy
    exact hlm (he1.symm.trans he2)
  have hpn':p≠n:=fun h=>hdp (h ▸ (G.mem_dirLines i).mp hn |>.2)
  obtain ⟨z,hzp,hzn⟩:=G.meet_exists p n hpn'
  have hzd:z≠d:=fun h=>hdp (h ▸ hzp)
  have hz:=G.slice_of_dir i hd hn hzn hzd
  obtain ⟨e,he⟩:=hproj z hz
  have hzc:=G.affine_pair_colors i c hc hbk hpn z hz
  have hxe:=G.projection_exact i c hc hab hak hbk hpl hpm hcard z hzc e he ⟨x,hx⟩ hxa
  obtain ⟨p',hxp',hzp',hyp'⟩:=he ⟨x,hx⟩
  have hxz:x≠z:=fun h=>hln (G.dir_unique i hd hl hn hx (h.symm ▸ hz))
  have hpEq:=G.unique_slice hxz hxp ((G.mem_slice).mpr ⟨hzp,G.slice_sub hz⟩) hxp' hzp'
  have hpm':p≠m:=fun h=>hdp (h ▸ (G.mem_dirLines i).mp hm |>.2)
  have heq:=G.unique_meet hpm' (G.slice_pts hyp) (G.slice_pts hy)
    (G.slice_pts (hpEq.symm ▸ hyp')) (G.slice_pts (e ⟨x,hx⟩).property)
  exact hak (hxe.symm.trans (heq ▸ hyk))

#print axioms no_three_parallel_palettes
end PlaneDeg.Plane
