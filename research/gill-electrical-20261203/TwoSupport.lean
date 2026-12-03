module
public import TieContrast

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq OA] [DecidableEq OB]

def rowContrast (W:A→B→OA→OB→ℝ) (x:A) (o p:OA) (b:B→OB) : ℝ :=
  ∑ j,(W x j o (b j)-W x j p (b j))

omit [DecidableEq B] [DecidableEq OA] [DecidableEq OB] in theorem row_contrast_nonneg
    (W:A→B→OA→OB→ℝ) (L:ℝ) (hvalid:∀ a b,payoff W a b≤L)
    (a:A→OA) (b:B→OB) (h:payoff W a b=L)
    (x:A) (o p:OA) (ha:a x=o) : 0≤rowContrast W x o p b := by
  have hh:=row_optimal W L hvalid a b h x p
  rw [ha] at hh
  unfold rowContrast
  rw [Finset.sum_sub_distrib]
  linarith

omit [DecidableEq B] [DecidableEq OA] [DecidableEq OB] in theorem row_contrast_nonpos
    (W:A→B→OA→OB→ℝ) (L:ℝ) (hvalid:∀ a b,payoff W a b≤L)
    (a:A→OA) (b:B→OB) (h:payoff W a b=L)
    (x:A) (o p:OA) (ha:a x=p) : rowContrast W x o p b≤0 := by
  have hh:=row_optimal W L hvalid a b h x o
  rw [ha] at hh
  unfold rowContrast
  rw [Finset.sum_sub_distrib]
  linarith

/-- In a proper facet without actual quantum violation, a nonconstant
output contrast cannot be supported on at most two opposite settings.
Any other terms may contribute an arbitrary constant. This statement
permits arbitrary outcome types, provided the named extrema exist. -/
theorem no_advantage_two_support
    (W:A→B→OA→OB→ℝ) (L:ℝ) (hvalid:∀ a b,payoff W a b≤L)
    (hfacet:ProperFacet W L)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v,0<ε → restrictedBornScore W a₂ a₃ b₂ b₃ ε u v≤L)
    (x:A) (y z:B) (o p:OA) (k:ℝ) (f g:OB→ℝ)
    (yl yh zl zh:OB)
    (hdecomp:∀ b,rowContrast W x o p b=k+f (b y)+g (b z))
    (hf:∀ q, W x y o q-W x y p q=f q)
    (hfmin:∀ q,f yl≤f q) (hfmax:∀ q,f q≤f yh)
    (hgmin:∀ q,g zl≤g q) (hgmax:∀ q,g q≤g zh) :
    f yl=f yh := by
  have he:=facet_event_coverage W L hfacet
  obtain ⟨a₀,b₀,h0,ha0,hb0⟩:=he x y o yl
  obtain ⟨a₁,b₁,h1,ha1,hb1⟩:=he x y p yh
  obtain ⟨a₂,b₂,h2,ha2,hb2⟩:=he x z o zl
  obtain ⟨a₃,b₃,h3,ha3,hb3⟩:=he x z p zh
  have hq0:=row_contrast_nonneg W L hvalid a₀ b₀ h0 x o p ha0
  have hq1:=row_contrast_nonpos W L hvalid a₁ b₁ h1 x o p ha1
  have hq2:=row_contrast_nonneg W L hvalid a₂ b₂ h2 x o p ha2
  have hq3:=row_contrast_nonpos W L hvalid a₃ b₃ h3 x o p ha3
  rw [hdecomp,hb0] at hq0
  rw [hdecomp,hb1] at hq1
  rw [hdecomp,hb2] at hq2
  rw [hdecomp,hb3] at hq3
  have hsum0:k+f yl+g zh=0 := by linarith [hgmax (b₀ z),hfmin (b₃ y)]
  have hsum1:k+f yh+g zl=0 := by linarith [hgmin (b₁ z),hfmax (b₂ y)]
  have hz0:rowContrast W x o p b₀=0 := by
    rw [hdecomp,hb0]
    linarith [hgmax (b₀ z)]
  have hz1:rowContrast W x o p b₁=0 := by
    rw [hdecomp,hb1]
    linarith [hgmin (b₁ z)]
  have ht0 : (∑ j,W x j (a₀ x) (b₀ j))=(∑ j,W x j (a₁ x) (b₀ j)) := by
    rw [ha0,ha1]
    unfold rowContrast at hz0
    rw [Finset.sum_sub_distrib] at hz0
    linarith
  have ht1 : (∑ j,W x j (a₀ x) (b₁ j))=(∑ j,W x j (a₁ x) (b₁ j)) := by
    rw [ha0,ha1]
    unfold rowContrast at hz1
    rw [Finset.sum_sub_distrib] at hz1
    linarith
  have hh:=no_advantage_tied_contrast W L a₀ a₁ b₀ b₁ h0 h1 hno x ht0 ht1 y
  rw [ha0,ha1,hb0,hb1] at hh
  linarith [hf yl,hf yh]

/-- Strict oscillation inequality: in a nonviolated proper facet no
nonconstant local output contrast at one opposite setting can have range
at least the entire remaining contrast range. The latter may be any
explicit valid bound, not necessarily attained. -/
theorem no_advantage_strict_range
    (W:A→B→OA→OB→ℝ) (L:ℝ) (hvalid:∀ a b,payoff W a b≤L)
    (hfacet:ProperFacet W L)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v,0<ε → restrictedBornScore W a₂ a₃ b₂ b₃ ε u v≤L)
    (x:A) (y:B) (o p:OA) (f:OB→ℝ) (g:(B→OB)→ℝ)
    (yl yh:OB) (glo ghi:ℝ)
    (hdecomp:∀ b,rowContrast W x o p b=f (b y)+g b)
    (hf:∀ q,W x y o q-W x y p q=f q)
    (hlo:∀ b,glo≤g b) (hhi:∀ b,g b≤ghi)
    (hnt:f yl<f yh) : f yh-f yl<ghi-glo := by
  have he:=facet_event_coverage W L hfacet
  obtain ⟨a₀,b₀,h0,ha0,hb0⟩:=he x y o yl
  obtain ⟨a₁,b₁,h1,ha1,hb1⟩:=he x y p yh
  have hq0:=row_contrast_nonneg W L hvalid a₀ b₀ h0 x o p ha0
  have hq1:=row_contrast_nonpos W L hvalid a₁ b₁ h1 x o p ha1
  rw [hdecomp,hb0] at hq0
  rw [hdecomp,hb1] at hq1
  by_contra! hr
  have hz0:rowContrast W x o p b₀=0 := by
    rw [hdecomp,hb0]
    linarith [hhi b₀,hlo b₁]
  have hz1:rowContrast W x o p b₁=0 := by
    rw [hdecomp,hb1]
    linarith [hhi b₀,hlo b₁]
  have ht0 : (∑ j,W x j (a₀ x) (b₀ j))=(∑ j,W x j (a₁ x) (b₀ j)) := by
    rw [ha0,ha1]
    unfold rowContrast at hz0
    rw [Finset.sum_sub_distrib] at hz0
    linarith
  have ht1 : (∑ j,W x j (a₀ x) (b₁ j))=(∑ j,W x j (a₁ x) (b₁ j)) := by
    rw [ha0,ha1]
    unfold rowContrast at hz1
    rw [Finset.sum_sub_distrib] at hz1
    linarith
  have hh:=no_advantage_tied_contrast W L a₀ a₁ b₀ b₁ h0 h1 hno x ht0 ht1 y
  rw [ha0,ha1,hb0,hb1] at hh
  linarith [hf yl,hf yh]

#print axioms no_advantage_two_support
#print axioms no_advantage_strict_range
end
end GillBell
