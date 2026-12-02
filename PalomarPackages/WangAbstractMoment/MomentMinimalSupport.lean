module
public import MomentSupportCase2
public import MomentSupportCase2Residue
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]
/-- Source Lemma 3.3: at any grouped support satisfying the exact moment,
gradient and second-order necessary conditions, there are exactly k+1 nonzero
locations. All residue identities are replaced by polynomial interpolation. -/
theorem minimal_support {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h):
    Fintype.card I=k+1:=by
  have hLower:=support_card_lower H
  have hUpper:=no_k_plus_one_interiors H
  rw [interior_card τ σ (support_top_ne_min H)] at hUpper
  by_contra hn
  have hN:Fintype.card I=k+2:=by omega
  obtain ⟨lam,t,hlam,ht0,ht1,hL,hy1⟩:=residual_affine_root H hN
  have hR:=support_case2_residue_sum H hN t lam ht0 ht1 hlam hL
  exact case2_tangent_contradiction H hN lam t hlam ht0 ht1 hL hy1 hR
#print axioms minimal_support
end
end WangMomentSharp
