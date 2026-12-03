module
public import CrossGoodRank
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {I:Type}[Fintype I][DecidableEq I]

theorem effect_unnormalized_bound {E X:Op I}(hE:effect E)(hX:X.PosSemidef):
    0≤pairing E X∧pairing E X≤trR X:=by
  refine ⟨psd_pairing hE.1 hX,?_⟩
  have h:=psd_pairing hE.2 hX
  rw[pairing_sub_left,pairing_one_left] at h
  linarith

def crossOuter (u v:I→ℂ):Op I:=outer u v+outer v u

/-- The elementary coherent-tail estimate needs no continuity
assumption, eigenvalue approximation, or external entropy theorem. -/
theorem crossOuter_bound (u v:I→ℂ){γ:ℝ}(hγ:0<γ):
    let Z:=((γ:ℂ) • ketProj u+((1/γ:ℝ):ℂ) • ketProj v)
    (Z-crossOuter u v).PosSemidef∧(Z+crossOuter u v).PosSemidef:=by
  let a:=Real.sqrt γ
  let b:=1/a
  have ha:0<a:=Real.sqrt_pos.2 hγ
  have hA:a*a=γ:=by rw[←pow_two,Real.sq_sqrt hγ.le]
  have hAB:a*b=1:=by unfold b;field_simp[ha.ne']
  have hB:b*b=1/γ:=by
    unfold b
    field_simp[ha.ne',hγ.ne'] <;> nlinarith only[hA]
  let Z:=((γ:ℂ) • ketProj u+((1/γ:ℝ):ℂ) • ketProj v)
  have hm:Z-crossOuter u v=ketProj ((a:ℂ) • u-(b:ℂ) • v):=by
    unfold Z crossOuter
    simp only[proj_outer,outer_sub_l,outer_sub_r,outer_smul_l,outer_smul_r,
      Complex.conj_ofReal,smul_sub,smul_add,smul_smul,←Complex.ofReal_mul,hA,hB,hAB,
      mul_comm b a,Complex.ofReal_one,one_smul]
    abel
  have hp:Z+crossOuter u v=ketProj ((a:ℂ) • u+(b:ℂ) • v):=by
    unfold Z crossOuter
    simp only[proj_outer,outer_add_l,outer_add_r,outer_smul_l,outer_smul_r,
      Complex.conj_ofReal,smul_sub,smul_add,smul_smul,←Complex.ofReal_mul,hA,hB,hAB,
      mul_comm b a,Complex.ofReal_one,one_smul]
    abel
  exact ⟨hm.symm ▸ ketProj_psd _,hp.symm ▸ ketProj_psd _⟩

theorem pure_tail_effect (u v:I→ℂ){γ:ℝ}(hγ:0<γ){E:Op I}(hE:effect E):
    |pairing E (ketProj (u+v))-pairing E (ketProj u)|≤
      γ*trR (ketProj u)+(1+1/γ)*trR (ketProj v):=by
  have h:=crossOuter_bound u v hγ
  dsimp only[] at h
  have hm:=psd_pairing hE.1 h.1
  have hp:=psd_pairing hE.1 h.2
  rw[pairing_sub_right,pairing_add_right,pairing_smul_right,pairing_smul_right] at hm
  rw[pairing_add_right,pairing_add_right,pairing_smul_right,pairing_smul_right] at hp
  have hu:=effect_unnormalized_bound hE (ketProj_psd u)
  have hv:=effect_unnormalized_bound hE (ketProj_psd v)
  have hg:=mul_le_mul_of_nonneg_left hu.2 hγ.le
  have hb:=mul_le_mul_of_nonneg_left hv.2 (by positivity:0≤1/γ)
  have he:ketProj (u+v)=ketProj u+ketProj v+crossOuter u v:=by
    unfold crossOuter
    simp only[proj_outer,outer_add_l,outer_add_r]
    abel
  rw[he,pairing_add_right,pairing_add_right,abs_le]
  constructor <;> nlinarith only[hm,hp,hu.1,hu.2,hv.1,hv.2,hg,hb]

variable {m N:ℕ}

theorem approximate_state_error (w:Weights m)(δ:ℝ){γ:ℝ}(hγ:0<γ):
    TestClose (γ+(2+1/γ)*badMass w δ N) (goodApprox w δ N) (wordTensor w.state N):=by
  intro E hE
  have hloc (f:LabelTuple m N):
      |pairing E (ketProj (fullKet w f))-pairing E (ketProj (goodKet w δ f))|≤
        γ*trR (ketProj (goodKet w δ f))+(1+1/γ)*trR (ketProj (badKet w δ f)):=by
    rw[full_good_bad w δ f]
    exact pure_tail_effect _ _ hγ hE
  have hsum:|(∑f:LabelTuple m N,pairing E (ketProj (fullKet w f)))-
      (∑f:LabelTuple m N,pairing E (ketProj (goodKet w δ f)))|≤
      γ*goodMass w δ N+(1+1/γ)*badMass w δ N:=by
    rw[←sum_sub_distrib]
    calc
      _≤∑f:LabelTuple m N,|pairing E (ketProj (fullKet w f))-pairing E (ketProj (goodKet w δ f))|:=
        abs_sum_le_sum_abs _ _
      _≤∑f:LabelTuple m N,(γ*trR (ketProj (goodKet w δ f))+(1+1/γ)*trR (ketProj (badKet w δ f))):=
        sum_le_sum fun f _=>hloc f
      _=_:=by
        simp only[sum_add_distrib,←mul_sum,goodKet,badKet,orientKet_trace,goodMass,badMass]
  let P:Op (WordPair m N):=ketProj (evec (baseWord m N,baseWord m N))
  have hP:density P:=⟨ketProj_psd _,by unfold P;rw[proj_outer,trace_outer,inner_evec];simp⟩
  have hp:=effect_unnormalized_bound hE hP.1
  rw[trR_density hP] at hp
  have hb:0≤badMass w δ N:=badMass_nonneg w δ N
  have hb0:0≤(badMass w δ N)*pairing E P:=mul_nonneg hb hp.1
  have hb1:(badMass w δ N)*pairing E P≤badMass w δ N:=mul_le_of_le_one_right hb hp.2
  have hg:goodMass w δ N≤1:=by linarith[mass_partition w δ N]
  have hg1:=mul_le_mul_of_nonneg_left hg hγ.le
  unfold goodApprox
  rw[full_state_ensemble,pairing_add_right,pairing_smul_right,pairing_sum_right',pairing_sum_right',abs_le]
  rw[abs_le] at hsum
  change -(γ+(2+1/γ)*badMass w δ N)≤
    badMass w δ N*pairing E P+(∑f:LabelTuple m N,pairing E (ketProj (goodKet w δ f)))-
      (∑f:LabelTuple m N,pairing E (ketProj (fullKet w f)))∧
    badMass w δ N*pairing E P+(∑f:LabelTuple m N,pairing E (ketProj (goodKet w δ f)))-
      (∑f:LabelTuple m N,pairing E (ketProj (fullKet w f)))≤γ+(2+1/γ)*badMass w δ N
  constructor <;> nlinarith only[hsum.1,hsum.2,hb0,hb1,hg1,hb]

#print axioms crossOuter_bound
#print axioms approximate_state_error
end
end Cross
end General
end PlatypusPPT
