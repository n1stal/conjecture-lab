module
public import NLFTSpectralFixed
public import BaxterTopMass
public import NLFTLp2

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Exact circle-sup error between the true spectral solution and its
homogeneous finite truncation, with a uniform contraction argument. -/
theorem fixed_hom_error (s:Mode)(X:Laurent)(D k:ℕ)(hk:0<k)(C u:ℝ)
    (hX:Band D X)(hXC:CircleBound X u)(hC:1≤C)(hsmall:8*C^2*u≤1)
    (hL:HalfCircleBound D C)(hq:homRatio k C u≤1/2)
    (g:Laurent)(hg:AntiBand D g)(hgC:CircleBound g (fixedRadius C u))
    (hfix:g=fixedStep s X g):
    CircleBound (g-homTrunc s X k)
      (2*C*(k:ℝ)^2*(C*u)^2*(homRatio k C u)^(k-1)) := by
  let r:=fixedRadius C u
  let p:=homTrunc s X k
  let e:ℝ:=C*(k:ℝ)^2*(C*u)^2*(homRatio k C u)^(k-1)
  have hC0:0≤C:=by linarith
  have hu:0≤u:=circle_nonneg hXC
  have hr:0≤r:=(fixedRadius_bounds C u hC hu hsmall).1
  have hp:AntiBand D p:=homTrunc_band s hX k
  have hpC:CircleBound p r:=homTrunc_circle_bound s hX hC0 hu hL hXC hq
  have he:CircleBound (fixedStep s X p-p) e:=by
    exact homTrunc_residual_circle s hk hX hC0 hu hL hXC hq
  have he0:0≤e:=circle_nonneg he
  have hboot (B:ℝ)(hB:CircleBound (g-p) B):CircleBound (g-p) (B/2+e) := by
    have ht:=fixedStep_diff_circle s X D C u B hC hsmall hL g p hg hp hgC hpC hB
    have hs:fixedStep s X g-fixedStep s X p+(fixedStep s X p-p)=g-p:=by
      rw [←hfix]
      ring
    rw [←hs]
    exact circle_add ht he
  have hseq (j:ℕ):CircleBound (g-p) (2*e+2*r*(1/2:ℝ)^j) := by
    induction j with
    | zero =>
      apply circle_weaken (circle_sub hgC hpC)
      rw [pow_zero,mul_one]
      linarith
    | succ j ih =>
      apply circle_weaken (hboot _ ih)
      rw [pow_succ]
      ring_nf
      linarith
  intro z hz
  have hlim:Tendsto (fun j:ℕ=>2*e+2*r*(1/2:ℝ)^j) atTop (𝓝 (2*e)) := by
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
    simpa using (tendsto_const_nhds.add (ht.const_mul (2*r)))
  have h:=ge_of_tendsto hlim (Filter.Eventually.of_forall (fun j=>hseq j z hz))
  dsimp [e,p] at h
  convert h using 1
  ring

/-- Coefficient L¹ mass on any finite set is bounded by the square root
of its cardinality times the actual circle-sup norm, by finite
Parseval and Cauchy-Schwarz. -/
theorem finite_mass_circle (p:Laurent)(S:Finset ℤ)(B:ℝ)(hB:CircleBound p B)(M:ℕ)
    (hM:S.card≤M^2):
    ∑ j∈S,‖coef p j‖≤(M:ℝ)*B := by
  have h0:0≤B:=circle_nonneg hB
  have h2:∑ j∈S,‖coef p j‖^2≤l2Sq p := by
    have h:=l2_sum_sq_le (l2Emb p) S
    simpa only [l2Emb_apply,l2Emb_norm_sq] using h
  have hC: (∑ j∈S,‖coef p j‖)^2≤(S.card:ℝ)*(∑ j∈S,‖coef p j‖^2):=by
    simpa only [one_mul,Finset.sum_const,one_pow,nsmul_eq_mul,mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun _=>(1:ℝ)) (fun j=>‖coef p j‖))
  have hMp:(S.card:ℝ)≤(M:ℝ)^2:=by exact_mod_cast hM
  have hSq:=h2.trans (l2Sq_le_circle p B h0 hB)
  have hmul:=mul_le_mul hMp hSq (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity : 0≤(M:ℝ)^2)
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (mul_nonneg (by positivity) h0)).mp
  rw [mul_pow]
  exact hC.trans hmul

/-- The pure homogeneous top coefficient mass survives the true
spectral fixed point. This is a finite coefficient inequality, valid
for either sign of the determinant. -/
theorem fixed_top_mass (s:Mode)(X:Laurent)(g:Laurent)(k m:ℕ)(hk:0<k)
    (Ω:Finset ℤ)(hcard:Ω.card≤m^(2*k))
    (hz:∀ n<k,∀ j∈Ω,coef (signedHom s X n) j=0)
    (B:ℝ)(hB:CircleBound (g-homTrunc s X k) B):
    (∑ j∈Ω,‖coef (signedHom s X k) j‖)≤
      Wnorm (1+g)+(m:ℝ)^k*B := by
  let p:=homTrunc s X k
  have hcard':Ω.card≤(m^k)^2:=by
    rw [←pow_mul,show k*2=2*k by omega]
    exact hcard
  have he:=finite_mass_circle (g-p) Ω B hB (m^k) hcard'
  have hcoef (j:ℤ)(hj:j∈Ω):coef (signedHom s X k) j=coef (1+g) j-coef (g-p) j:=by
    have h0:=hz 0 hk j hj
    have hone:coef (1:Laurent) j=0:=by simpa [signedHom] using h0
    rw [←homTrunc_top_coeff s X k hk j (fun n hn=>hz n hn j hj)]
    dsimp [p]
    rw [hone,zero_add]
    ring
  calc
    _ ≤ ∑ j∈Ω,(‖coef (1+g) j‖+‖coef (g-p) j‖) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hcoef j hj]
      exact norm_sub_le _ _
    _ = (∑ j∈Ω,‖coef (1+g) j‖)+(∑ j∈Ω,‖coef (g-p) j‖):=Finset.sum_add_distrib
    _ ≤ _:=add_le_add (sum_norm_coeff_le _ _) (by exact_mod_cast he)

#print axioms fixed_hom_error
#print axioms finite_mass_circle
#print axioms fixed_top_mass
end BaxterNLFT
end

