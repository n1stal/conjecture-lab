module
public import SpectralSubspaceCoordinates

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {A B I:Type*}[Fintype A][Fintype B][Fintype I]
  [DecidableEq A][DecidableEq B][DecidableEq I][Nonempty I]

/-- Arbitrarily small uniform common-factor column approximation, with
explicit tolerance parameter, for the clipped residual concentration. -/
theorem common_columns_tolerance (Q:Matrix (A×B) I ℂ)(hq:Qᴴ*Q=1)
    (η:ℝ)(he:0<η)(he1:η≤1/1000)
    (h:∀w:I→ℂ,mass w=1→
      ¬((1-η^2/2) •(1:Matrix B B ℂ)-reducedB (Q*ᵥw)).PosSemidef):
    ∃P:Matrix (A×B) I ℂ,CommonColumns P∧‖P-Q‖≤Real.sqrt (Fintype.card I)*(33*η):=by
  let τ:ℝ:=η^2/2
  have τp:0≤τ:=by unfold τ;positivity
  have τ1:τ<1:=by
    unfold τ
    have e:η^2≤(1/1000:ℝ)^2:=(sq_le_sq₀ he.le (by norm_num)).mpr he1
    nlinarith
  have τsqrt:Real.sqrt (2*τ)=η:=by unfold τ;rw [show 2*(η^2/2)=η^2 by ring,Real.sqrt_sq_eq_abs,abs_of_pos he]
  let q(i:I):A×B→ℂ:=fun a=>Q a i
  have hcol:columnsOf q=Q:=by ext a i;rfl
  have hmass(i:I):mass (q i)=1:=isometry_col_mass Q hq i
  have horth(i j:I)(hne:i≠j):linf (q i) (q j)=0:=
    (isometry_col_inner Q hq i j).trans (ite_eq_right hne)
  have hQ(i:I):Q*ᵥ(Pi.single i 1)=q i:=by
    rw [Matrix.mulVec_single,MulOpposite.op_one,one_smul]
    funext a
    rfl
  have single(i:I):∃a:A→ℂ,∃b:B→ℂ,eNorm a=1∧eNorm b=1∧eNorm (prodVec a b-q i)≤η:=by
    have hi:=h (Pi.single i 1) (unit_basis_mass i)
    rw [hQ i] at hi
    obtain ⟨a,b,ha,hb,hn⟩:=near_product_of_small_gap (q i) (hmass i) τp τ1 hi
    rw [τsqrt,eNorm_sub_symm] at hn
    exact ⟨a,b,ha,hb,hn⟩
  choose a b ha hb hn using single
  have pairs(i j:I)(hne:i≠j):
      ∃x:A→ℂ,∃y:B→ℂ,eNorm x=1∧eNorm y=1∧
        eNorm (holeFrameScale •(q i+q j)-prodVec x y)≤η:=by
    let w:=holeFrameScale •((Pi.single i 1:I→ℂ)+Pi.single j 1)
    have mw:mass w=1:=paired_basis_mass i j hne
    have ew:Q*ᵥw=holeFrameScale •(q i+q j):=by
      unfold w
      rw [Matrix.mulVec_smul,Matrix.mulVec_add,hQ i,hQ j]
    obtain ⟨x,y,hx,hy,hxy⟩:=near_product_of_small_gap (Q*ᵥw) (by rw [isometry_mass Q hq,mw])
      τp τ1 (h w mw)
    rw [τsqrt,ew] at hxy
    exact ⟨x,y,hx,hy,hxy⟩
  have hcf:=common_factor_family q a b (fun i=>eNorm_unit (hmass i)) ha hb horth
    he.le he1 hn pairs
  rcases hcf with ⟨a0,b0,hu,hd⟩|⟨a0,b0,hu,hd⟩
  · let P:=columnsOf (fun i=>prodVec a0 (b0 i))
    refine ⟨P,Or.inl ⟨a0,b0,rfl⟩,?_⟩
    have h1:=columnsDistance (fun i=>prodVec a0 (b0 i)) q (33*η) (by positivity) hd
    rwa [hcol] at h1
  · let P:=columnsOf (fun i=>prodVec (a0 i) b0)
    refine ⟨P,Or.inr ⟨a0,b0,rfl⟩,?_⟩
    have h1:=columnsDistance (fun i=>prodVec (a0 i) b0) q (33*η) (by positivity) hd
    rwa [hcol] at h1
end
end SchmidtCollar
#print axioms SchmidtCollar.common_columns_tolerance
