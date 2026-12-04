import UCSizeRootGeometry
import HereditaryFinal
import HereditaryDistance
import Mathlib.Logic.Equiv.Basic

/-! Source-only marked-root relabeling for the actual minimum-weight UC
comparator. The root is placed at the unused high bit, retaining every
row that did not contain it. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability
open Finset EcclesDimensionFree EcclesDimensionFree.Elem Hered
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α]

private theorem code_map_same (l : List α) (f : α → α) (A : Finset α)
    (h : ∀ x ∈ l, f x ∈ A ↔ x ∈ A) :
    orderCode (l.map f) A=orderCode l A := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (List.mem_cons_self)
    have ht : ∀ y ∈ l, f y∈A ↔ y∈A := fun y hy=>h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons,orderCode,List.length_map,ih ht]
    by_cases hm : x∈A
    · simp [hm,hx.mpr hm]
    · have hfm : f x∉A := fun h => hm (hx.mp h)
      simp [hm,hfm]

private theorem swap_mem_ground {J : Finset α} {x y z : α}
    (hx : x∈J) (hy : y∈J) (hz : z∈J) : Equiv.swap x y z∈J := by
  by_cases hzx : z=x
  · subst z
    simp [hx,hy]
  by_cases hzy : z=y
  · subst z
    simp [hx,hy]
  simpa [Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz

private theorem swap_inv (x y z : α) : Equiv.swap x y (Equiv.swap x y z)=z := by
  by_cases hzx : z=x
  · subst z
    simp
  by_cases hzy : z=y
  · subst z
    simp
  simp only [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private theorem swap_code_same (l : List α) (A : Finset α) {x y : α}
    (hx : x∉A) (hy : y∉A) :
    orderCode (l.map (Equiv.swap x y)) A=orderCode l A := by
  apply code_map_same
  intro z _
  by_cases hzx : z=x
  · subst z
    simp [hx,hy]
  by_cases hzy : z=y
  · subst z
    simp [hx,hy]
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- The actual truncation comparator at the lower half of an ordered cube
can be moved to avoid an arbitrary marked root x. The only rows lost in
that relabeling are rows which contained x to begin with. -/
theorem ordered_colex_swap_root (J : Finset α) (x : α) (hx : x∈J)
    (l : List α) (hn : l.Nodup) (hl : l.toFinset=J)
    (t : ℕ) (ht : t≤2^(J.erase x).card) :
    ∃ L : List α, L.Nodup ∧ L.toFinset=J.erase x ∧
      (orderedColex l t \ orderedColex L t).card ≤ degree (orderedColex l t) x := by
  classical
  cases l with
  | nil =>
    simp at hl
    rw [←hl] at hx
    simp at hx
  | cons y l =>
    have hhn := List.nodup_cons.mp hn
    have hy : y∈J := by rw [←hl]; simp
    have hlen : l.length=(J.erase x).card := by
      have hh := List.toFinset_card_of_nodup hn
      rw [hl,List.length_cons] at hh
      rw [Finset.card_erase_of_mem hx]
      omega
    have hcap : t≤2^l.length := by rw [hlen]; exact ht
    have hdrop : orderedColex (y::l) t=orderedColex l t :=
      ordered_drop_head l hhn.1 hcap
    by_cases hxy : x=y
    · subst y
      have hset : l.toFinset=J.erase x := by
        rw [←hl,List.toFinset_cons,Finset.erase_insert (by simpa using hhn.1)]
      exact ⟨l,hhn.2,hset,by rw [hdrop]; simp⟩
    · let L := l.map (Equiv.swap x y)
      have hnL : L.Nodup := hhn.2.map (Equiv.swap x y).injective
      have hset : L.toFinset=J.erase x := by
        ext z
        constructor
        · intro hz
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
          have haJ : a∈J := by rw [←hl]; exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ ha)
          refine Finset.mem_erase.mpr ⟨?_,swap_mem_ground hx hy haJ⟩
          intro he
          have h : a=y := (Equiv.swap x y).injective
            (by rw [he,Equiv.swap_apply_right])
          exact hhn.1 (h ▸ ha)
        · intro hz
          obtain ⟨hzx,hzJ⟩ := Finset.mem_erase.mp hz
          let a := Equiv.swap x y z
          have haJ : a∈J := swap_mem_ground hx hy hzJ
          have hay : a≠y := by
            intro he
            exact hzx ((Equiv.swap x y).injective (by rw [show Equiv.swap x y z=y from he,
              Equiv.swap_apply_left]))
          have hal : a∈l := by
            have hm : a∈(y::l) := by apply List.mem_toFinset.mp; rwa [hl]
            rcases List.mem_cons.mp hm with h | h
            · exact (hay h).elim
            · exact h
          exact List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨a,hal,swap_inv x y z⟩)
      have hdist : (orderedColex (y::l) t\orderedColex L t) ⊆
          (orderedColex (y::l) t).filter (fun A=>x∈A) := by
        intro A ha
        obtain ⟨hA,hnA⟩ := Finset.mem_sdiff.mp ha
        refine Finset.mem_filter.mpr ⟨hA,?_⟩
        by_contra hax
        have hAl : A∈orderedColex l t := hdrop ▸ hA
        obtain ⟨hAs,hAc⟩ := mem_ordered.mp hAl
        have hay : y∉A := fun h=>hhn.1 (List.mem_toFinset.mp (hAs h))
        have hAJ : A⊆J := by
          have := (mem_ordered.mp hA).1
          rwa [hl] at this
        have hs : A⊆L.toFinset := by
          rw [hset]
          intro z hz
          exact Finset.mem_erase.mpr ⟨fun e=>hax (e ▸ hz),hAJ hz⟩
        exact hnA (mem_ordered.mpr ⟨hs,by dsimp [L];rw [swap_code_same l A hax hay];exact hAc⟩)
      exact ⟨L,hnL,hset,Finset.card_le_card hdist⟩

theorem cone_card {x : α} {H : Family α} (h : ∀ A∈H,x∉A) :
    (rootCone x H).card=H.card := by
  unfold rootCone
  apply Finset.card_image_of_injOn
  intro A ha B hb e
  simpa [Finset.erase_insert (h A ha),Finset.erase_insert (h B hb)] using
    congrArg (fun T:Finset α=>T.erase x) e

theorem cone_missing {x : α} {H G : Family α}
    (hH : ∀ A∈H,x∉A) (hG : ∀ A∈G,x∉A) :
    (rootCone x H\rootCone x G).card=(H\G).card := by
  have he : rootCone x H\rootCone x G=rootCone x (H\G) := by
    ext A
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr
        ⟨T,Finset.mem_sdiff.mpr ⟨hT,fun ht=>hn (Finset.mem_image.mpr ⟨T,ht,rfl⟩)⟩,rfl⟩
    · intro h
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hT
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨T,hm,rfl⟩,?_⟩
      intro hg
      obtain ⟨U,hU,e⟩ := Finset.mem_image.mp hg
      have hTU : U=T := by
        simpa [Finset.erase_insert (hG U hU),Finset.erase_insert (hH T hm)] using
          congrArg (fun S:Finset α=>S.erase x) e
      exact hn (hTU ▸ hU)
  rw [he,cone_card (fun A h=>hH A (Finset.mem_sdiff.mp h).1)]

section
variable [Fintype α]

/-- Shape of the marked-root cone. The original simply rooted family B is
close to one actual colex cone, with its root in the correct unused high
coordinate. The premise T⊆D comes from the x-first compression. -/
theorem root_shape (J : Finset α) (B D : Family α) (x : α) (hx : x∈J)
    (hD : IsLower D) (hDs : support D J) (hcard : D.card=B.card)
    (hT : rootTail B x⊆D) (t : ℕ) (htB : t≤B.card)
    (htJ : t≤2^(J.erase x).card) :
    ∃ l : List α, l.Nodup ∧ l.toFinset=J.erase x ∧
      (B\rootCone x (orderedColex l t)).card ≤
        2*(B.card-(rootFamily B x).card)+2*(scale*deficit D)+(B.card-t) := by
  classical
  let T := rootTail B x
  have hcT : T.card=(rootFamily B x).card := tail_card B x
  have hroot : rootFamily B x⊆B := fun A h=>(Finset.mem_filter.mp h).1
  have hrootcard := Finset.card_le_card hroot
  obtain ⟨l,hn,hl,hclose⟩ := hereditary_edge_stability J D hD hDs
  let G := orderedColex l D.card
  let H := orderedColex l t
  change (D\G).card≤scale*deficit D at hclose
  have hlen : l.length=J.card := by rw [←List.toFinset_card_of_nodup hn,hl]
  have hGcap : D.card≤2^l.length := by rw [hlen]; exact support_card_le hDs
  have hGc : G.card=D.card := ordered_card l _ hn hGcap
  have hHc : H.card=t := ordered_card l _ hn (by omega)
  have hHG : H⊆G := ordered_mono l (by omega)
  have hGclose : (G\D).card≤scale*deficit D := by
    rw [Finset.card_sdiff_comm hGc]
    exact hclose
  have hTG : (T\G).card≤scale*deficit D := by
    apply le_trans _ hclose
    apply Finset.card_le_card
    intro A ha
    exact Finset.mem_sdiff.mpr ⟨hT (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩
  have hGTx : degree G x≤(G\T).card := by
    unfold degree
    apply Finset.card_le_card
    intro A ha
    obtain ⟨hA,hxA⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_sdiff.mpr ⟨hA,fun h=>rootTail_avoids B x A h hxA⟩
  have hGT := missing_triangle G D T
  have hDT : (D\T).card=D.card-T.card := Finset.card_sdiff_of_subset hT
  rw [hDT,hcard,hcT] at hGT
  have hdHx := degree_mono hHG x
  have hGH : (G\H).card=G.card-H.card := Finset.card_sdiff_of_subset hHG
  have hTH := missing_triangle T G H
  rw [hGH,hGc,hcard,hHc] at hTH
  obtain ⟨L,hLn,hLs,hHH'⟩ := ordered_colex_swap_root J x hx l hn hl t htJ
  let H' := orderedColex L t
  change (H\H').card≤degree H x at hHH'
  have havoid : ∀ A∈H',x∉A := by
    intro A ha hxa
    have hs := (mem_ordered.mp ha).1
    rw [hLs] at hs
    exact (Finset.mem_erase.mp (hs hxa)).1 rfl
  have hTH' := missing_triangle T H H'
  have hBC := missing_triangle B (rootFamily B x) (rootCone x H')
  have hbRoot : (B\rootFamily B x).card=B.card-(rootFamily B x).card :=
    Finset.card_sdiff_of_subset hroot
  have hcone := cone_missing (rootTail_avoids B x) havoid
  rw [cone_tail_exact] at hcone
  rw [hbRoot,hcone] at hBC
  change (B\rootCone x H').card≤B.card-(rootFamily B x).card+(T\H').card at hBC
  refine ⟨L,hLn,hLs,?_⟩
  change (B\rootCone x H').card≤_
  omega

end
#print axioms ordered_colex_swap_root
#print axioms root_shape
end
end UCSizeStability

