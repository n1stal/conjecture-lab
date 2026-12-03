module
public import FacetBridge
public import AntipodalHessian

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B]

/-- Any pair of deterministic tight strategies gives an actual binary
restriction, allowing both original outcome labels to coincide at ignored
settings. The two arbitrary original tight strategies become the antipodal
binary reference pair. -/
theorem pair_reference (W:A→B→OA→OB→ℝ) (L:ℝ)
    (a₀ a₁:A→OA) (b₀ b₁:B→OB)
    (h0:payoff W a₀ b₀=L) (h1:payoff W a₁ b₁=L) :
    let T:=restricted W a₀ a₁ b₀ b₁
    classicalScore (rA T) (rB T) (rCross T) (fun _=>1) (fun _=>1)=L-rConst T ∧
    classicalScore (rA T) (rB T) (rCross T) (fun _=>-1) (fun _=>-1)=L-rConst T := by
  dsimp
  let T:=restricted W a₀ a₁ b₀ b₁
  have hp:=binary_fourier_sum T (fun _=>0) (fun _=>0)
  have hn:=binary_fourier_sum T (fun _=>1) (fun _=>1)
  change payoff W a₀ b₀ = _ at hp
  have hb : (∑ i,∑ j,T i j 1 1)=payoff W a₁ b₁ := by simp [T,restricted,pick,payoff]
  rw [hb] at hn
  simp [bitSign] at hp hn
  constructor <;> linarith

/-- Necessary pairwise physical Hessian condition for arbitrary finite-setting,
arbitrary-outcome nonviolated Bell inequalities. -/
theorem no_advantage_pair_tangent (W:A→B→OA→OB→ℝ) (L:ℝ)
    (a₀ a₁:A→OA) (b₀ b₁:B→OB)
    (h0:payoff W a₀ b₀=L) (h1:payoff W a₁ b₁=L)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v, 0<ε →
      restrictedBornScore W a₂ a₃ b₂ b₃ ε u v≤L)
    (ε:ℝ) (hε:0<ε) (u:A→ℝ) (v:B→ℝ) :
    let T:=restricted W a₀ a₁ b₀ b₁
    0≤tangentQ (rA T) (rB T) (rCross T) ε u v := by
  dsimp
  let T:=restricted W a₀ a₁ b₀ b₁
  let K:=L-rConst T
  obtain ⟨hp,hn⟩:=pair_reference W L a₀ a₁ b₀ b₁ h0 h1
  apply no_advantage_tangentQ (rA T) (rB T) (rCross T) K ε hε hp hn _ u v
  intro x y
  have h:=hno a₀ a₁ b₀ b₁ ε x y hε
  change (∑ i,∑ j,∑ a:Bit,∑ b:Bit,T i j a b*prob ε (x i) (y j) a b)≤L at h
  rw [weighted_fourier] at h
  dsimp [K]; linarith

/-- Necessary compressed kernel identity for every pair of actual deterministic
tight strategies, not merely globally complementary strategies. -/
theorem no_advantage_pair_kernel (W:A→B→OA→OB→ℝ) (L:ℝ)
    (a₀ a₁:A→OA) (b₀ b₁:B→OB)
    (h0:payoff W a₀ b₀=L) (h1:payoff W a₁ b₁=L)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v, 0<ε →
      restrictedBornScore W a₂ a₃ b₂ b₃ ε u v≤L)
    (u:A→ℝ) (v:B→ℝ)
    (hker:tangentQ (rA (restricted W a₀ a₁ b₀ b₁)) (rB (restricted W a₀ a₁ b₀ b₁))
        (rCross (restricted W a₀ a₁ b₀ b₁)) 1 u v=0) :
    marginQ (rA (restricted W a₀ a₁ b₀ b₁)) (rB (restricted W a₀ a₁ b₀ b₁)) u v=0 := by
  let T:=restricted W a₀ a₁ b₀ b₁
  let K:=L-rConst T
  obtain ⟨hp,hn⟩:=pair_reference W L a₀ a₁ b₀ b₁ h0 h1
  apply no_advantage_kernel_margin (rA T) (rB T) (rCross T) K hp hn _ u v hker
  intro ε hε x y
  have h:=hno a₀ a₁ b₀ b₁ ε x y hε
  change (∑ i,∑ j,∑ a:Bit,∑ b:Bit,T i j a b*prob ε (x i) (y j) a b)≤L at h
  rw [weighted_fourier] at h
  dsimp [K]; linarith

#print axioms no_advantage_pair_tangent
#print axioms no_advantage_pair_kernel
end
end GillBell
