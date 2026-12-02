module
public import AffineGrid
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) (i : L) (c : P → Fin 3)

lemma no_full_palette : ∀ k x y z : Fin 3,x≠k→y≠k→z≠k→
    x=y ∨ x=z ∨ y=z := by
  intro k x y z
  fin_cases k <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

lemma allowed_omit (hc:G.rainbowFree (some i) c) :
    ∃ k:Fin 3,∀ d∈G.pts i,∃ a:Fin 3,G.allowedColor i c d a ∧ a≠k := by
  classical
  have h : ∃ k:Fin 3, ¬∃ d∈G.pts i,G.forcedColor i c d k := by
    by_contra hh
    push Not at hh
    obtain ⟨d,hd,h0⟩:=hh 0
    obtain ⟨e,he,h1⟩:=hh 1
    obtain ⟨f,hf,h2⟩:=hh 2
    exact G.no_three_forced_colors i c hd he hf (by decide) (by decide) (by decide) h0 h1 h2
  obtain ⟨k,hk⟩:=h
  refine ⟨k,fun d hd=>?_⟩
  by_contra hd'
  push Not at hd'
  obtain ⟨a,ha⟩:=G.allowed_exists i c hc hd
  have hak:=hd' a ha
  have hf:G.forcedColor i c d k:=⟨hak ▸ ha,hd'⟩
  exact hk ⟨d,hd,hf⟩

theorem affine_color_extends (hc:G.rainbowFree (some i) c) :
    ∃ c' : P→Fin 3, (∀ x∈G.visible (some i), c' x=c x) ∧ G.rainbowFree none c' := by
  classical
  obtain ⟨k,hchoose⟩:=G.allowed_omit i c hc
  let c' : P→Fin 3 := fun x => if hx:x∈G.pts i then Classical.choose (hchoose x hx) else c x
  have hvisible : ∀ x∈G.visible (some i), c' x=c x := by
    intro x hx
    exact dite_eq_right ((G.mem_visible_some i x).mp hx)
  have hinvisible : ∀ x∈G.pts i, G.allowedColor i c x (c' x) ∧ c' x≠k := by
    intro x hx
    simp only [c',dite_eq_left hx]
    exact Classical.choose_spec (hchoose x hx)
  refine ⟨c',hvisible,?_⟩
  intro l _ x hx y hy z hz
  rw [G.slice_none] at hx hy hz
  by_cases hl:l=i
  · subst l
    exact no_full_palette k (c' x) (c' y) (c' z)
      (hinvisible x hx).2 (hinvisible y hy).2 (hinvisible z hz).2
  have hSingle : ∀ u v w:P,u∈G.pts l→u∈G.pts i→v∈G.slice (some i) l→w∈G.slice (some i) l→
      c' u=c' v ∨ c' u=c' w ∨ c' v=c' w := by
    intro u v w hu hui hv hw
    have hv' := hvisible v (G.slice_sub hv)
    have hw' := hvisible w (G.slice_sub hw)
    by_cases h:c v=c w
    · exact Or.inr (Or.inr (hv'.trans (h.trans hw'.symm)))
    have hdir:l∈G.dirLines i u:=(G.mem_dirLines i).mpr ⟨hl,hu⟩
    have hh: G.pairPalette i c l (c v) (c w):=⟨⟨v,hv,rfl⟩,⟨w,hw,rfl⟩⟩
    rcases (hinvisible u hui).1 l hdir (c v) (c w) h hh with he|he
    · exact Or.inl (he.trans hv'.symm)
    · exact Or.inr (Or.inl (he.trans hw'.symm))
  by_cases hxI : x∈G.pts i
  · by_cases hyI:y∈G.pts i
    · exact Or.inl (congrArg c' (G.unique_meet hl hx hxI hy hyI))
    · by_cases hzI:z∈G.pts i
      · exact Or.inr (Or.inl (congrArg c' (G.unique_meet hl hx hxI hz hzI)))
      · exact hSingle x y z hx hxI ((G.mem_slice).mpr ⟨hy,(G.mem_visible_some i y).mpr hyI⟩)
          ((G.mem_slice).mpr ⟨hz,(G.mem_visible_some i z).mpr hzI⟩)
  · have hxV:x∈G.slice (some i) l:=(G.mem_slice).mpr ⟨hx,(G.mem_visible_some i x).mpr hxI⟩
    by_cases hyI:y∈G.pts i
    · by_cases hzI:z∈G.pts i
      · exact Or.inr (Or.inr (congrArg c' (G.unique_meet hl hy hyI hz hzI)))
      · have hh:=hSingle y x z hy hyI hxV ((G.mem_slice).mpr ⟨hz,(G.mem_visible_some i z).mpr hzI⟩)
        exact hh.elim (fun h=>Or.inl h.symm) (fun h=>h.elim (fun h=>Or.inr (Or.inr h)) (fun h=>Or.inr (Or.inl h)))
    · have hyV:y∈G.slice (some i) l:=(G.mem_slice).mpr ⟨hy,(G.mem_visible_some i y).mpr hyI⟩
      by_cases hzI:z∈G.pts i
      · have hh:=hSingle z x y hz hzI hxV hyV
        exact hh.elim (fun h=>Or.inr (Or.inl h.symm))
          (fun h=>h.elim (fun h=>Or.inr (Or.inr h.symm)) Or.inl)
      · have hzV:z∈G.slice (some i) l:=(G.mem_slice).mpr ⟨hz,(G.mem_visible_some i z).mpr hzI⟩
        rw [hvisible x (G.slice_sub hxV),hvisible y (G.slice_sub hyV),hvisible z (G.slice_sub hzV)]
        exact hc l ((active_some i l).mpr hl) x hxV y hyV z hzV

#print axioms affine_color_extends
end PlaneDeg.Plane
