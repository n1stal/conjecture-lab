module
public import CapeMatching
public import CapePrefix

open Equiv
set_option linter.unusedSectionVars false
@[expose] public section
namespace CapeZemel
noncomputable section
namespace BracketMatching

variable {α : Type*} [DecidableEq α] [LinearOrder α]
variable {S T : Finset α}

def castGround (h : S=T) (M : BracketMatching S) : BracketMatching T := h ▸ M

@[simp] theorem castGround_arcs (h : S=T) (M : BracketMatching S) :
    (castGround h M).arcs = M.arcs := by subst T; rfl

@[simp] theorem castGround_lefts (h : S=T) (M : BracketMatching S) :
    (castGround h M).lefts = M.lefts := by subst T; rfl

@[simp] theorem castGround_rights (h : S=T) (M : BracketMatching S) :
    (castGround h M).rights = M.rights := by subst T; rfl

def relabel (M : BracketMatching S) (f : Equiv.Perm α)
    (ho : ∀ a ∈ S, ∀ b ∈ S, f a < f b ↔ a < b) :
    BracketMatching (S.map f.toEmbedding) where
  arcs := M.arcs.map (f.prodCongr f).toEmbedding
  endpoints := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    have h := M.endpoints q hq
    exact ⟨Finset.mem_map.mpr ⟨q.1,h.1,rfl⟩,Finset.mem_map.mpr ⟨q.2,h.2,rfl⟩⟩
  ordered := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    have h := M.endpoints q hq
    exact (ho q.1 h.1 q.2 h.2).mpr (M.ordered q hq)
  disjoint := by
    intro p hp q hq hpq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
    have hab : a ≠ b := fun h => hpq (congrArg _ h)
    have h := M.disjoint a ha b hb hab
    exact ⟨fun e => h.1 (f.injective e),fun e => h.2.1 (f.injective e),
      fun e => h.2.2.1 (f.injective e),fun e => h.2.2.2 (f.injective e)⟩
  noCross := by
    intro p hp q hq hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
    have haS := M.endpoints a ha
    have hbS := M.endpoints b hb
    exact M.noCross a ha b hb ⟨(ho a.1 haS.1 b.1 hbS.1).mp hc.1,
      (ho b.1 hbS.1 a.2 haS.2).mp hc.2.1,
      (ho a.2 haS.2 b.2 hbS.2).mp hc.2.2⟩
  interior := by
    intro p hp z hz h1 h2
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    have haS := M.endpoints a ha
    obtain ⟨q,hq,hxq⟩ := M.interior a ha x hx
      ((ho a.1 haS.1 x hx).mp h1) ((ho x hx a.2 haS.2).mp h2)
    refine ⟨(f.prodCongr f) q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    rcases hxq with h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (congrArg f h)

@[simp] theorem relabel_card (M : BracketMatching S) (f : Equiv.Perm α)
    (ho : ∀ a ∈ S, ∀ b ∈ S, f a < f b ↔ a < b) :
    (M.relabel f ho).arcs.card = M.arcs.card := by simp [relabel]

@[simp] theorem relabel_lefts (M : BracketMatching S) (f : Equiv.Perm α)
    (ho : ∀ a ∈ S, ∀ b ∈ S, f a < f b ↔ a < b) :
    (M.relabel f ho).lefts = M.lefts.map f.toEmbedding := by
  ext x
  change x ∈ (M.arcs.map (f.prodCongr f).toEmbedding).image Prod.fst ↔
    x ∈ M.lefts.map f.toEmbedding
  constructor
  · intro hx
    obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨q.1,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hpx⟩
  · intro hx
    obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(f.prodCongr f) q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,hyx⟩

@[simp] theorem relabel_rights (M : BracketMatching S) (f : Equiv.Perm α)
    (ho : ∀ a ∈ S, ∀ b ∈ S, f a < f b ↔ a < b) :
    (M.relabel f ho).rights = M.rights.map f.toEmbedding := by
  ext x
  change x ∈ (M.arcs.map (f.prodCongr f).toEmbedding).image Prod.snd ↔
    x ∈ M.rights.map f.toEmbedding
  constructor
  · intro hx
    obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨q.2,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hpx⟩
  · intro hx
    obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(f.prodCongr f) q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,hyx⟩

theorem map_symm_map (S : Finset α) (f : Equiv.Perm α) :
    (S.map f.toEmbedding).map f.symm.toEmbedding = S := by
  ext x; simp

def relabelEquiv (S : Finset α) (f : Equiv.Perm α)
    (ho : ∀ a ∈ S, ∀ b ∈ S, f a < f b ↔ a < b) :
    BracketMatching S ≃ BracketMatching (S.map f.toEmbedding) where
  toFun M := M.relabel f ho
  invFun N := castGround (map_symm_map S f) (N.relabel f.symm (by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    simpa using (ho x hx y hy).symm))
  left_inv M := by
    apply ext_arcs
    rw [castGround_arcs]
    change ((M.arcs.map (f.prodCongr f).toEmbedding).map
      (f.symm.prodCongr f.symm).toEmbedding) = M.arcs
    ext p; rcases p with ⟨a,b⟩; simp
  right_inv N := by
    apply ext_arcs
    change (Finset.map (f.prodCongr f).toEmbedding
      (castGround _ (N.relabel f.symm _)).arcs) = N.arcs
    rw [castGround_arcs]
    change ((N.arcs.map (f.symm.prodCongr f.symm).toEmbedding).map
      (f.prodCongr f).toEmbedding) = N.arcs
    ext p; rcases p with ⟨a,b⟩; simp

instance [Fintype α] : Fintype (BracketMatching S) :=
  Fintype.ofInjective BracketMatching.arcs (fun _ _ h => ext_arcs h)

end BracketMatching

/-- Swapping consecutive labels is order-preserving on a set containing
at most one of them. -/
theorem adjacent_swap_order {n : ℕ} (S : Column n) {i j : Fin n}
    (hadj : j.val=i.val+1) (hS : ¬ (i∈S ∧ j∈S)) :
    ∀ a ∈ S, ∀ b ∈ S, Equiv.swap i j a < Equiv.swap i j b ↔ a < b := by
  have hij : i<j := by change i.val<j.val; omega
  intro a ha b hb
  by_cases hai : a=i
  · subst a
    have hbj : b≠j := fun he => hS ⟨ha,he ▸ hb⟩
    by_cases hbi : b=i
    · subst b; simp
    · rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hbi hbj]
      have hbev : b.val≠j.val := fun e => hbj (Fin.ext e)
      change j.val < b.val ↔ i.val < b.val
      omega
  by_cases haj : a=j
  · subst a
    have hbi : b≠i := fun he => hS ⟨he ▸ hb,ha⟩
    by_cases hbj : b=j
    · subst b; simp
    · rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hbi hbj]
      have hbev : b.val≠j.val := fun e => hbj (Fin.ext e)
      change i.val < b.val ↔ j.val < b.val
      omega
  by_cases hbi : b=i
  · subst b
    rw [Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne hai haj]
    have hnev : a.val≠i.val := fun e => hai (Fin.ext e)
    change a.val < j.val ↔ a.val < i.val
    omega
  by_cases hbj : b=j
  · subst b
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hai haj]
    have hnev : a.val≠i.val := fun e => hai (Fin.ext e)
    change a.val < i.val ↔ a.val < j.val
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hai haj,Equiv.swap_apply_of_ne_of_ne hbi hbj]

end
end CapeZemel
