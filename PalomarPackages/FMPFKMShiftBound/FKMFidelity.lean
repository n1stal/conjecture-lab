module
public import FKMModel
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Rev
public import FMPBinomial
@[expose] public section
namespace FKM
open Finset Polynomial
noncomputable section

theorem SkewShape.mem_cells (S:SkewShape) (i j:ℕ):
    (i,j)∈S.cells ↔ i<S.rows ∧ S.inner i≤j ∧ j<S.outer i := by
  rw [SkewShape.cells,mem_filter]
  change (((i,j)∈(range S.rows) ×ˢ (range (S.outer 0))) ∧ _) ↔ _
  rw [mem_product]
  simp only [mem_range]
  constructor
  · rintro ⟨⟨hi,_⟩,hj,hj'⟩
    exact ⟨hi,hj,hj'⟩
  · rintro ⟨hi,hj,hj'⟩
    exact ⟨⟨hi,lt_of_lt_of_le hj' (S.outer_antitone (Nat.zero_le _))⟩,hj,hj'⟩

/-- All cells of the axis-aligned rectangle between two comparable cells
    belong to the skew diagram, by the monotonicity of both partitions. -/
theorem SkewShape.rectangle_between (S:SkewShape)
    {x y z:ℕ×ℕ} (hx:x∈S.cells) (hy:y∈S.cells) (h₁:x≤z) (h₂:z≤y):
    z∈S.cells := by
  obtain ⟨hxrow,hxleft,_⟩: x.1<S.rows ∧ S.inner x.1≤x.2 ∧ x.2<S.outer x.1 :=
    (S.mem_cells _ _).mp hx
  obtain ⟨hyrow,_,hyright⟩: y.1<S.rows ∧ S.inner y.1≤y.2 ∧ y.2<S.outer y.1 :=
    (S.mem_cells _ _).mp hy
  apply (S.mem_cells _ _).mpr
  exact ⟨lt_of_le_of_lt h₂.1 hyrow,
    (S.inner_antitone h₁.1).trans (hxleft.trans h₁.2),
    lt_of_le_of_lt h₂.2 (lt_of_lt_of_le hyright (S.outer_antitone h₂.1))⟩

def SkewShape.Adjacent (S:SkewShape) (x y:↥S.cells):Prop :=
  (x.val.1=y.val.1 ∧ x.val.2+1=y.val.2) ∨
  (x.val.1+1=y.val.1 ∧ x.val.2=y.val.2)

theorem SkewShape.adjacent_le {S:SkewShape} {x y:↥S.cells} (h:S.Adjacent x y):
    x.val≤y.val := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact ⟨by omega,by omega⟩

theorem SkewShape.adjacent_iff_mono {S:SkewShape} {t:ℕ}
    (f:↥S.cells→Fin t):
    (∀ x y,S.Adjacent x y→f x≤f y) ↔ ∀ x y,x.val≤y.val→f x≤f y := by
  constructor
  · intro h x y hxy
    have aux : ∀ d:ℕ,∀ (x' y':↥S.cells),x'.val≤y'.val→
        y'.val.1+y'.val.2-(x'.val.1+x'.val.2)=d→f x'≤f y' := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro x' y' hle heq
        have hrowLe:=hle.1
        have hcolLe:=hle.2
        by_cases hSame:x'=y'
        · rw [hSame]
        · have hne:x'.val≠y'.val := fun he=>hSame (Subtype.ext he)
          have hlt:x'.val.1<y'.val.1 ∨ x'.val.2<y'.val.2 := by
            by_contra! hh
            exact hne (Prod.ext (le_antisymm hle.1 hh.1) (le_antisymm hle.2 hh.2))
          rcases hlt with hrow|hcol
          · let p:ℕ×ℕ := (x'.val.1+1,x'.val.2)
            have hp1:x'.val≤p:=⟨by simp [p],le_rfl⟩
            have hp2:p≤y'.val:=⟨by dsimp [p];omega,hle.2⟩
            let z:↥S.cells:=⟨p,S.rectangle_between x'.property y'.property hp1 hp2⟩
            have hz:S.Adjacent x' z:=Or.inr ⟨rfl,rfl⟩
            apply (h _ _ hz).trans
            apply ih (y'.val.1+y'.val.2-(z.val.1+z.val.2)) _ z y' hp2 rfl
            dsimp [z,p];omega
          · let p:ℕ×ℕ := (x'.val.1,x'.val.2+1)
            have hp1:x'.val≤p:=⟨le_rfl,by simp [p]⟩
            have hp2:p≤y'.val:=⟨hle.1,by dsimp [p];omega⟩
            let z:↥S.cells:=⟨p,S.rectangle_between x'.property y'.property hp1 hp2⟩
            have hz:S.Adjacent x' z:=Or.inl ⟨rfl,rfl⟩
            apply (h _ _ hz).trans
            apply ih (y'.val.1+y'.val.2-(z.val.1+z.val.2)) _ z y' hp2 rfl
            dsimp [z,p];omega
    exact aux _ _ _ hxy rfl
  · exact fun h x y hxy=>h _ _ (SkewShape.adjacent_le hxy)

/-- Decreasing adjacent plane-partition convention of the source. -/
def SkewShape.SourceFillings (S:SkewShape) (t:ℕ) :=
  {f:↥S.cells→Fin t // ∀ x y, S.Adjacent x y→f y≤f x}

def SkewShape.reverseEquiv (S:SkewShape) (t:ℕ): S.CountMaps t≃S.SourceFillings t where
  toFun f:=⟨fun x=>(f.val x).rev,fun x y h=>by
    rw [Fin.rev_le_rev]
    exact f.property x y (SkewShape.adjacent_le h)⟩
  invFun g:=⟨fun x=>(g.val x).rev,(S.adjacent_iff_mono _).mp (fun x y h=>by
    rw [Fin.rev_le_rev]
    exact g.property x y h)⟩
  left_inv f:=by
    apply Subtype.ext
    funext x
    simp
  right_inv g:=by
    apply Subtype.ext
    funext x
    simp

theorem SkewShape.orderCount_eq_source (S:SkewShape) (t:ℕ):
    S.orderCount t=Nat.card (S.SourceFillings t) :=
  Nat.card_congr (S.reverseEquiv t)

#print axioms SkewShape.orderCount_eq_source
end
end FKM
