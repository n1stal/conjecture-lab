module
public import F16Proof.Interference
@[expose] public section
/-! Direct source-only proof of the exact shifted-product Fourier
identity. All input wavefunctions are actual complex L² functions. -/
namespace F16
noncomputable section
open MeasureTheory Complex FourierTransform Filter Set
open scoped BigOperators ENNReal FourierTransform ComplexConjugate
  RealInnerProductSpace ComplexInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {m:ℕ}
local notation "μ" => (volume : Measure (Pos m))
local notation "ν" => (volume : Measure (Phase m))

theorem parity_measurable {f:Wave m} (h:Measurable f) : Measurable (parity f) :=
  h.comp measurable_neg

theorem displacement_measurable {f:Wave m} (h:Measurable f) (z:Phase m) :
    Measurable (displacement z f) := by
  unfold displacement phaseChar
  exact (show Continuous (fun x:Pos m=>Complex.exp ((2*Real.pi*inner ℝ
    (x-(1/2:ℝ) • z.fst) z.snd:ℝ)*Complex.I)) by fun_prop).measurable.mul
      (h.comp (measurable_id.sub measurable_const))

theorem parity_waveSq (f:Wave m):waveSq (parity f)=waveSq f := by
  unfold waveSq parity
  exact integral_neg_eq_self (fun x:Pos m=>‖f x‖^2) μ

theorem ambiguity_memLp {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hf2:MemLp f 2 μ) (hg2:MemLp g 2 μ) : MemLp (ambiguity f g) 2 ν :=
  amp_memLp hf (parity_measurable hg) hf2 (parity_memLp hg2)

theorem ambiguity_bound {f g:Wave m} (hf2:MemLp f 2 μ) (hg2:MemLp g 2 μ)
    (z:Phase m):‖ambiguity f g z‖≤Real.sqrt (waveSq f)*Real.sqrt (waveSq g) := by
  have h:=amp_bound hf2 (parity_memLp hg2) z
  rw [parity_waveSq] at h
  exact h

theorem ambiguity_literal (f g:Wave m)(z:Phase m):
    ambiguity f g z=∫ u:Pos m,phaseChar u z.snd*star (f (u+(1/2:ℝ) • z.fst))*g (u-(1/2:ℝ) • z.fst) := by
  unfold ambiguity parity amp kernel phaseChar
  apply integral_congr_ae
  exact Eventually.of_forall fun u=>by
    change phaseChar u z.snd * (star (f ((1/2:ℝ) • z.fst+u))*g (-((1/2:ℝ) • z.fst-u))) =
      phaseChar u z.snd * star (f (u+(1/2:ℝ) • z.fst))*g (u-(1/2:ℝ) • z.fst)
    rw [add_comm ((1/2:ℝ) • z.fst) u,neg_sub]
    ring

/-- The exact Demange ambiguity symmetry for arbitrary physical L² waves.
F is integrable and in L². Proof uses actual inverse Fourier modulation
pairing and a measure-preserving affine two-position-coordinate map. -/
theorem ambiguity_product_symmetry {f g:Wave m}
    (hf:Measurable f) (hg:Measurable g)
    (hf2:MemLp f 2 μ) (hg2:MemLp g 2 μ) (w:Phase m) :
    symFourierInt m (fun z=>ambiguity f g z*star (ambiguity g f z)) w =
      ambiguity f g w*star (ambiguity g f w) := by
  let X:=w.fst
  let Y:=w.snd
  let K (s u:Pos m):ℂ:=kernel f (parity g) s u
  let L (s u:Pos m):ℂ:=kernel g (parity f) s u
  let χ (s:Pos m):ℂ:=phaseChar s (-Y)
  have hK:=kernel_joint_memLp hf (parity_measurable hg) hf2 (parity_memLp hg2)
  have hL:=kernel_joint_memLp hg (parity_measurable hf) hg2 (parity_memLp hf2)
  have hLshift : MemLp (fun z:Pos m×Pos m=>L z.1 (z.2+X)) 2 (Measure.prod μ μ) :=
    hL.comp_measurePreserving ((MeasurePreserving.id μ).prod
      (measurePreserving_add_right μ X))
  have hχ := phaseChar_memLp_multiply hK measurable_fst (-Y)
  have hPair : Integrable (fun z:Pos m×Pos m=>χ z.1*K z.1 z.2*star (L z.1 (z.2+X)))
      (Measure.prod μ μ) := hχ.integrable_mul (memLp_star hLshift)
  have hAF:=ambiguity_memLp hf hg hf2 hg2
  have hAG:=ambiguity_memLp hg hf hg2 hf2
  have hχA : MemLp (fun z:Phase m=>
      phaseChar z.fst (-Y)*phaseChar X z.snd*ambiguity f g z) 2 ν := by
    have hm1 := phaseChar_memLp_multiply hAF
      (WithLp.continuous_snd 2 (Pos m) (Pos m)).measurable X
    have hm2 := phaseChar_memLp_multiply hm1
      (WithLp.continuous_fst 2 (Pos m) (Pos m)).measurable (-Y)
    have he(z:Phase m):phaseChar z.snd X=phaseChar X z.snd:=by
      unfold phaseChar
      rw [real_inner_comm z.snd X]
    simpa only [he,mul_assoc] using hm2
  have hA : Integrable (fun z:Phase m=>phaseChar z.fst (-Y)*phaseChar X z.snd*
      ambiguity f g z*star (ambiguity g f z)) ν := hχA.integrable_mul (memLp_star hAG)
  have hmp:=WithLp.volume_preserving_toLp (Pos m) (Pos m)
  have hAp:=hmp.integrable_comp_of_integrable hA
  let C (z:Pos m×Pos m) : Pos m×Pos m :=
    (z.1+(1/2:ℝ) • X,(1/2:ℝ) • X-z.2)
  have hC : MeasurePreserving C (Measure.prod μ μ) (Measure.prod μ μ) :=
    (measurePreserving_add_right μ ((1/2:ℝ) • X)).prod
      (pos_reflect_preserving ((1/2:ℝ) • X))
  have hC' : MeasurePreserving (C ∘ crossCoordinates m) (Measure.prod μ μ) (Measure.prod μ μ) :=
    hC.comp (crossCoordinates_preserving m)
  let F (P:Pos m):ℂ :=
    phaseChar P (-Y)*star (f (P-(1/2:ℝ) • X))*g (P+(1/2:ℝ) • X)
  let G (Q:Pos m):ℂ :=
    phaseChar Q Y*star (f (Q+(1/2:ℝ) • X))*g (Q-(1/2:ℝ) • X)
  let FG (z:Pos m×Pos m):ℂ:=F z.1*G z.2
  have hEq :
      (fun z:Pos m×Pos m=>χ z.1*K z.1 z.2*star (L z.1 (z.2+X))) =
        FG ∘ C ∘ crossCoordinates m := by
    funext z
    have h1:((1/2:ℝ) • z.1+z.2+(1/2:ℝ) • X)-(1/2:ℝ) • X=
        (1/2:ℝ) • z.1+z.2 :=by module
    have h2:((1/2:ℝ) • z.1+z.2+(1/2:ℝ) • X)+(1/2:ℝ) • X=
        (1/2:ℝ) • z.1+(z.2+X) :=by module
    have h3:((1/2:ℝ) • X-((1/2:ℝ) • z.1-z.2))+(1/2:ℝ) • X=
        -((1/2:ℝ) • z.1-(z.2+X)) :=by module
    have h4:((1/2:ℝ) • X-((1/2:ℝ) • z.1-z.2))-(1/2:ℝ) • X=
        -((1/2:ℝ) • z.1-z.2) :=by module
    simp only [χ,K,L,FG,C,F,G,crossCoordinates_apply,Function.comp_def,kernel,parity,star_mul,star_star,
      h1,h2,h3,h4]
    have hphase : phaseChar ((1/2:ℝ) • z.1+z.2+(1/2:ℝ) • X) (-Y)*
      phaseChar ((1/2:ℝ) • X-((1/2:ℝ) • z.1-z.2)) Y=phaseChar z.1 (-Y) := by
      unfold phaseChar
      rw [←Complex.exp_add]
      congr 1
      simp only [inner_add_left,inner_sub_left,inner_smul_left,inner_neg_right,RCLike.conj_to_real]
      push_cast; ring
    rw [←hphase]; ring
  have hF : (∫ P:Pos m,F P)=ambiguity f g (-w) := by
    rw [ambiguity_literal]
    unfold F X Y
    apply integral_congr_ae
    exact Eventually.of_forall fun u=>by simp [WithLp.neg_fst,WithLp.neg_snd,smul_neg,sub_neg_eq_add,
      sub_eq_add_neg]
  have hG : (∫ Q:Pos m,G Q)=ambiguity f g w := by
    rw [ambiguity_literal]
  have hMeasEmb : MeasurableEmbedding (C ∘ crossCoordinates m) := by
    let e : Pos m×Pos m ≃ᵐ Pos m×Pos m :=
      { toFun:=C
        invFun:=fun z=>(z.1-(1/2:ℝ) • X,(1/2:ℝ) • X-z.2)
        left_inv:=by intro z;apply Prod.ext <;> simp [C,sub_sub_cancel]
        right_inv:=by intro z;apply Prod.ext <;> simp [C,sub_sub_cancel]
        measurable_toFun:=hC.measurable
        measurable_invFun:=by
          change Measurable (fun z:Pos m×Pos m=>(z.1-(1/2:ℝ) • X,(1/2:ℝ) • X-z.2))
          fun_prop }
    exact e.measurableEmbedding.comp (crossCoordinates m).measurableEmbedding
  calc
    _ = ∫ z:Phase m,phaseChar z.fst (-Y)*phaseChar X z.snd*ambiguity f g z*star (ambiguity g f z) := by
      unfold symFourierInt
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by
        change (Complex.exp ((2*Real.pi*(inner ℝ w.fst z.snd-inner ℝ w.snd z.fst):ℝ)*Complex.I)*
          (ambiguity f g z*star (ambiguity g f z)))=
          phaseChar z.fst (-Y)*phaseChar X z.snd*ambiguity f g z*star (ambiguity g f z)
        unfold phaseChar X Y
        rw [←Complex.exp_add]
        have hp:((2*Real.pi*
          (inner ℝ w.fst z.snd-inner ℝ w.snd z.fst):ℝ):ℂ)*Complex.I =
          ((2*Real.pi*inner ℝ z.fst (-w.snd):ℝ)*Complex.I)+
          ((2*Real.pi*inner ℝ w.fst z.snd:ℝ)*Complex.I) :=by
            simp only [inner_neg_right,real_inner_comm]
            push_cast; ring
        rw [hp]; ring
    _ = ∫ z:Pos m×Pos m,χ z.1*phaseChar X z.2*
      ambiguity f g (phasePair z.1 z.2)*star (ambiguity g f (phasePair z.1 z.2)) ∂(Measure.prod μ μ) := by
      exact (hmp.integral_comp (MeasurableEquiv.toLp 2 (Pos m×Pos m)).measurableEmbedding _).symm
    _ = ∫ s:Pos m,∫ t:Pos m,χ s*phaseChar X t*
      ambiguity f g (phasePair s t)*star (ambiguity g f (phasePair s t)) := integral_prod _ hAp
    _ = ∫ s:Pos m,∫ u:Pos m,χ s*K s u*star (L s (u+X)) := by
      apply integral_congr_ae
      filter_upwards [kernel_memLp_ae hf (parity_measurable hg) hf2 (parity_memLp hg2),
        kernel_memLp_ae hg (parity_measurable hf) hg2 (parity_memLp hf2)] with s hks hls
      have h := inverse_pair_translate (kernel_integrable hf (parity_measurable hg) hf2 (parity_memLp hg2) s)
        (kernel_integrable hg (parity_measurable hf) hg2 (parity_memLp hf2) s) hks hls X
      simp only [ambiguity,amp_fourierInv,phasePair,WithLp.toLp_fst,WithLp.toLp_snd]
      change (∫ t:Pos m,χ s*phaseChar X t*𝓕⁻ (K s) t*star (𝓕⁻ (L s) t))=
        ∫ u:Pos m,χ s*K s u*star (L s (u+X))
      calc
        _ = χ s*(∫ t:Pos m,phaseChar X t*𝓕⁻ (K s) t*star (𝓕⁻ (L s) t)) :=by
          rw [←integral_const_mul]; apply integral_congr_ae
          exact Eventually.of_forall fun t=>by ring
        _ = χ s*(∫ u:Pos m,K s u*star (L s (u+X))) :=by rw [h]
        _ = _ :=by
          rw [←integral_const_mul]
          apply integral_congr_ae
          exact Eventually.of_forall fun u=>by ring
    _ = ∫ z:Pos m×Pos m,χ z.1*K z.1 z.2*star (L z.1 (z.2+X)) ∂(Measure.prod μ μ) :=
      (integral_prod _ hPair).symm
    _ = ∫ z:Pos m×Pos m,FG z ∂(Measure.prod μ μ) := by
      rw [hEq]
      exact hC'.integral_comp hMeasEmb FG
    _ = (∫ P:Pos m,F P)*(∫ Q:Pos m,G Q) := integral_prod_mul F G
    _ = _ := by rw [hF,hG,ambiguity_reversal]; ring

theorem shifted_pure_symmetry {f:Wave m} (hf:Measurable f) (hf2:MemLp f 2 μ)
    (h z:Phase m) :
    symFourierInt m (shiftedPureProduct f h) z=shiftedPureProduct f h z := by
  let U:=displacement ((1/2:ℝ) • h) f
  let V:=displacement (-(1/2:ℝ) • h) (parity f)
  have hh:=ambiguity_product_symmetry (f:=U) (g:=V)
    (displacement_measurable hf ((1/2:ℝ) • h))
    (displacement_measurable (parity_measurable hf) (-(1/2:ℝ) • h))
    (displace_memLp hf2 ((1/2:ℝ) • h)) (displace_memLp (parity_memLp hf2) (-(1/2:ℝ) • h)) z
  have he (w:Phase m):ambiguity U V w=amp f f (w-h):=displaced_ambiguity f h w
  change symFourierInt m (fun w=>amp f f (w-h)*amp f f (-w-h)) z=
    amp f f (z-h)*amp f f (-z-h)
  simpa only [ambiguity_reversal,he] using hh

end
end F16
