module
public import F16Proof.Moyal
@[expose] public section
/-! Actual outer interference and ambiguity Fourier symmetry:
source-only derivation against ordinary L² Plancherel. No conditional
interference axiom in the final physical challenge. -/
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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem integral_star_eq {X:Type*} [MeasurableSpace X] {μX:Measure X}
    (f:X→ℂ):(∫ x,star (f x) ∂μX)=star (∫ x,f x ∂μX) := by
  change (∫ x,conj (f x) ∂μX)=conj (∫ x,f x ∂μX)
  exact integral_conj

theorem crossCoordinates_apply (m:ℕ) (z:Pos m×Pos m):
    crossCoordinates m z=((1/2:ℝ) • z.1+z.2,(1/2:ℝ) • z.1-z.2) := rfl

section Pairing
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def phaseChar (u p:E) : ℂ :=
  Complex.exp ((2*Real.pi*inner ℝ u p:ℝ)*Complex.I)

theorem phaseChar_norm (u p:E) : ‖phaseChar u p‖=1 := by
  simp [phaseChar,Complex.norm_exp,Complex.mul_re]

theorem phaseChar_conj (u p:E) : star (phaseChar u p)=phaseChar u (-p) := by
  unfold phaseChar
  rw [Complex.star_def,←Complex.exp_conj,inner_neg_right]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1 <;> push_cast <;> ring

theorem phaseChar_add_right (u p q:E) : phaseChar u (p+q)=phaseChar u p*phaseChar u q := by
  unfold phaseChar
  rw [inner_add_right,←Complex.exp_add]
  congr 1 <;> push_cast <;> ring

theorem phaseChar_add_left (u v p:E) : phaseChar (u+v) p=phaseChar u p*phaseChar v p := by
  unfold phaseChar
  rw [inner_add_left,←Complex.exp_add]
  congr 1 <;> push_cast <;> ring

theorem inverse_phaseChar (f:E→ℂ) (p:E) :
    𝓕⁻ f p=∫ u:E,phaseChar u p*f u := by
  rw [Real.fourierInv_eq']
  rfl

def conjMod (g:E→ℂ) (P:E) : E→ℂ := fun u=>star (g u)*phaseChar u (-P)

theorem conjMod_norm (g:E→ℂ) (P u:E) : ‖conjMod g P u‖=‖g u‖ := by
  simp [conjMod,norm_mul,phaseChar_norm]

theorem conjMod_memLp {g:E→ℂ} (h:MemLp g 2 volume) (P:E) :
    MemLp (conjMod g P) 2 volume := by
  apply h.congr_norm
  · unfold conjMod phaseChar
    exact h.aestronglyMeasurable.star.mul
      (show Continuous (fun u:E=>Complex.exp ((2*Real.pi*inner ℝ u (-P):ℝ)*Complex.I)) by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun u=>(conjMod_norm g P u).symm

theorem conjMod_integrable {g:E→ℂ} (h:Integrable g volume) (P:E) :
    Integrable (conjMod g P) volume := by
  apply h.congr'
  · unfold conjMod phaseChar
    exact h.aestronglyMeasurable.star.mul
      (show Continuous (fun u:E=>Complex.exp ((2*Real.pi*inner ℝ u (-P):ℝ)*Complex.I)) by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun u=>(conjMod_norm g P u).symm

theorem inverse_conjMod (g:E→ℂ) (P p:E) :
    star (𝓕⁻ (conjMod g P) p)=𝓕⁻ g (P-p) := by
  simp only [inverse_phaseChar,conjMod]
  rw [←integral_star_eq]
  apply integral_congr_ae
  exact Eventually.of_forall fun u=>by
    simp only [star_mul,star_star,phaseChar_conj,neg_neg]
    rw [sub_eq_add_neg,phaseChar_add_right]
    ring

/-- Bilinear physical Fourier pairing at P-p. Derived from the ordinary
inverse Plancherel equality; no delta functions or integrability shortcut. -/
theorem inverse_pair_reflect {f g:E→ℂ} (hf1:Integrable f volume) (hg1:Integrable g volume)
    (hf2:MemLp f 2 volume) (hg2:MemLp g 2 volume) (P:E) :
    (∫ p:E,𝓕⁻ f p*𝓕⁻ g (P-p))=∫ u:E,phaseChar u P*f u*g u := by
  have h:=inverse_plancherel (conjMod_integrable hg1 P) hf1
    (conjMod_memLp hg2 P) hf2
  simp_rw [inverse_conjMod] at h
  calc
    _ = ∫ p:E,𝓕⁻ g (P-p)*𝓕⁻ f p := by simp_rw [mul_comm]
    _ = ∫ u:E,star (conjMod g P u)*f u := h
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun u=>by
        simp [conjMod,star_mul,phaseChar_conj]
        ring

theorem inverse_translate (g:E→ℂ) (P p:E) :
    𝓕⁻ (fun u=>g (u+P)) p=phaseChar (-P) p*𝓕⁻ g p := by
  rw [inverse_phaseChar,inverse_phaseChar]
  have h := integral_add_right_eq_self
    (μ:=volume) (fun u:E=>phaseChar u p*g (u+P)) (-P)
  rw [←h]
  simp_rw [add_assoc,neg_add_cancel,add_zero,phaseChar_add_left]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u=>by ring

theorem inverse_pair_translate {f g:E→ℂ} (hf1:Integrable f volume) (hg1:Integrable g volume)
    (hf2:MemLp f 2 volume) (hg2:MemLp g 2 volume) (P:E) :
    (∫ p:E,phaseChar P p*𝓕⁻ f p*star (𝓕⁻ g p)) =
      ∫ u:E, f u*star (g (u+P)) := by
  have hg1' : Integrable (fun u=>g (u+P)) volume :=
    (measurePreserving_add_right volume P).integrable_comp_of_integrable hg1
  have hg2' : MemLp (fun u=>g (u+P)) 2 volume :=
    hg2.comp_measurePreserving (measurePreserving_add_right volume P)
  have h:=inverse_plancherel hg1' hf1 hg2' hf2
  simp_rw [inverse_translate,star_mul,phaseChar_conj,
    show ∀ p:E,phaseChar (-P) (-p)=phaseChar P p by
      intro p; simp [phaseChar,inner_neg_left,inner_neg_right]] at h
  calc
    _ = ∫ p:E,(phaseChar P p*star (𝓕⁻ g p))*𝓕⁻ f p := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p=>by ring
    _ = ∫ u:E,star (g (u+P))*f u := by
      rw [←h]
      apply integral_congr_ae
      exact Eventually.of_forall fun p=>by ring
    _ = _ := by simp_rw [mul_comm]

end Pairing

section Outer
variable {m:ℕ}
local notation "μ" => (volume : Measure (Pos m))
local notation "ν" => (volume : Measure (Phase m))

theorem phase_reflect_preserving (s:Phase m) :
    MeasurePreserving (fun z:Phase m=>s-z) ν ν := by
  have hn : MeasurePreserving (fun z:Phase m=>-z) ν ν :=
    (LinearIsometryEquiv.neg ℝ : Phase m ≃ₗᵢ[ℝ] Phase m).measurePreserving
  exact (measurePreserving_add_left ν s).comp hn

theorem pos_reflect_preserving (s:Pos m) :
    MeasurePreserving (fun z:Pos m=>s-z) μ μ := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_left μ s).comp (Measure.measurePreserving_neg μ)

theorem phaseChar_memLp_multiply {X E:Type*} [MeasurableSpace X] {μX:Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f:X→ℂ} (h:MemLp f 2 μX) {u:X→E} (hu:Measurable u) (p:E) :
    MemLp (fun x=>phaseChar (u x) p*f x) 2 μX := by
  apply h.congr_norm
  · unfold phaseChar
    exact ((show Continuous (fun x:E=>Complex.exp ((2*Real.pi*inner ℝ x p:ℝ)*Complex.I))
      by fun_prop).measurable.comp hu).aestronglyMeasurable.mul h.aestronglyMeasurable
  · exact Eventually.of_forall fun x=>by simp [norm_mul,phaseChar_norm]

/-- Exact outer interference for arbitrary actual complex position waves,
with no restriction to Schwartz, Gaussian or finite-energy states. -/
theorem outer_complex {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hf2:MemLp f 2 μ) (hg2:MemLp g 2 μ) (s:Phase m) :
    (∫ z:Phase m,amp f f z*amp g g (s-z)) =
      star (amp f g ((1/2:ℝ) • s))*amp f g ((1/2:ℝ) • s) := by
  let Q:=s.fst
  let P:=s.snd
  have hA : Integrable (fun z:Phase m=>amp f f z*amp g g (s-z)) ν :=
    (amp_memLp hf hf hf2 hf2).integrable_mul
      ((amp_memLp hg hg hg2 hg2).comp_measurePreserving (phase_reflect_preserving s))
  have hmp:=WithLp.volume_preserving_toLp (Pos m) (Pos m)
  have hAp:=hmp.integrable_comp_of_integrable hA
  let χ (u:Pos m):ℂ := phaseChar u P
  have hkf:=kernel_joint_memLp hf hf hf2 hf2
  have hkg:=kernel_joint_memLp hg hg hg2 hg2
  have hCov : MeasurePreserving (fun z:Pos m×Pos m=>(Q-z.1,z.2))
      (Measure.prod μ μ) (Measure.prod μ μ) :=
    (pos_reflect_preserving Q).prod (MeasurePreserving.id μ)
  have hkg' := hkg.comp_measurePreserving hCov
  have hχ := phaseChar_memLp_multiply hkf measurable_snd P
  have hK : Integrable (fun z:Pos m×Pos m=>χ z.2*kernel f f z.1 z.2*kernel g g (Q-z.1) z.2)
      (Measure.prod μ μ) := hχ.integrable_mul hkg'
  have hkgAE : ∀ᵐ q ∂μ,MemLp (kernel g g (Q-q)) 2 μ :=
    (pos_reflect_preserving Q).quasiMeasurePreserving.ae
      (kernel_memLp_ae hg hg hg2 hg2)
  let L (a:Pos m):ℂ := phaseChar (a-(1/4:ℝ) • Q) ((1/2:ℝ) • P)*
    star (f a)*g ((1/2:ℝ) • Q-a)
  let R (z:Pos m×Pos m):ℂ := L z.1*star (L z.2)
  have hR : (fun z:Pos m×Pos m=>χ z.2*kernel f f z.1 z.2*kernel g g (Q-z.1) z.2)
      = R ∘ crossCoordinates m := by
    funext z
    have h1:(1/2:ℝ) • (Q-z.1)+z.2=(1/2:ℝ) • Q-((1/2:ℝ) • z.1-z.2) := by module
    have h2:(1/2:ℝ) • (Q-z.1)-z.2=(1/2:ℝ) • Q-((1/2:ℝ) • z.1+z.2) := by module
    simp only [R,L,χ,kernel,crossCoordinates_apply,Function.comp_def,h1,h2,star_mul,star_star,
      phaseChar_conj]
    have hph : phaseChar ((1/2:ℝ) • z.1+z.2-(1/4:ℝ) • Q) ((1/2:ℝ) • P)*
      phaseChar ((1/2:ℝ) • z.1-z.2-(1/4:ℝ) • Q) (-((1/2:ℝ) • P))=phaseChar z.2 P := by
      unfold phaseChar
      rw [←Complex.exp_add]
      congr 1
      simp only [inner_add_left,inner_sub_left,inner_smul_left,inner_smul_right,inner_neg_right,
        RCLike.conj_to_real]
      push_cast
      ring
    rw [←hph]
    ring
  have hL : (∫ a:Pos m,L a)=amp f g ((1/2:ℝ) • s) := by
    have h : (∫ x:Pos m,L (x+(1/4:ℝ) • Q))=(∫ x:Pos m,L x) :=
      integral_add_right_eq_self L ((1/4:ℝ) • Q)
    rw [←h]
    unfold amp L kernel Q P
    apply integral_congr_ae
    exact Eventually.of_forall fun u=>by
      simp only [WithLp.smul_fst,WithLp.smul_snd,smul_smul,
        show (1/2:ℝ)*(1/2:ℝ)=1/4 by norm_num,add_sub_cancel_right,phaseChar]
      have ha:u+(1/4:ℝ) • s.fst=(1/4:ℝ) • s.fst+u:=add_comm _ _
      have hb:(1/2:ℝ) • s.fst-(u+(1/4:ℝ) • s.fst)=(1/4:ℝ) • s.fst-u:=by module
      rw [hb,ha]
      ring
  calc
    _ = ∫ z:Pos m×Pos m,amp f f (phasePair z.1 z.2)*amp g g (s-phasePair z.1 z.2)
        ∂(Measure.prod μ μ) := by
      exact (hmp.integral_comp (MeasurableEquiv.toLp 2 (Pos m×Pos m)).measurableEmbedding _).symm
    _ = ∫ q:Pos m,∫ p:Pos m,amp f f (phasePair q p)*amp g g (s-phasePair q p) :=
      integral_prod _ hAp
    _ = ∫ q:Pos m,∫ u:Pos m,χ u*kernel f f q u*kernel g g (Q-q) u := by
      apply integral_congr_ae
      filter_upwards [kernel_memLp_ae hf hf hf2 hf2,hkgAE] with q hq hq'
      simp only [amp_fourierInv,phasePair,WithLp.toLp_fst,WithLp.toLp_snd,
        WithLp.sub_fst,WithLp.sub_snd,←show Q=s.fst from rfl,←show P=s.snd from rfl]
      exact inverse_pair_reflect (kernel_integrable hf hf hf2 hf2 q)
        (kernel_integrable hg hg hg2 hg2 (Q-q)) hq hq' P
    _ = ∫ z:Pos m×Pos m,χ z.2*kernel f f z.1 z.2*kernel g g (Q-z.1) z.2 ∂(Measure.prod μ μ) :=
      (integral_prod _ hK).symm
    _ = ∫ z:Pos m×Pos m,R z ∂(Measure.prod μ μ) := by
      rw [hR]
      exact (crossCoordinates_preserving m).integral_comp' R
    _ = (∫ a:Pos m,L a)*(∫ b:Pos m,star (L b)) :=
      integral_prod_mul L (fun b:Pos m=>star (L b))
    _ = _ := by rw [integral_star_eq,hL]; ring

theorem outer_interference {f g:Wave m} (hf:Measurable f) (hg:Measurable g)
    (hf2:MemLp f 2 μ) (hg2:MemLp g 2 μ) (s:Phase m) :
    convolution (pureAmp f) (pureAmp g) s =
      ‖amp f g ((1/2:ℝ) • s)‖^2 := by
  have hre (v:Wave m) (z:Phase m):amp v v z=(pureAmp v z:ℂ) := by
    apply Complex.ext
    · rfl
    · simp [amp_self_real]
  have h:=outer_complex hf hg hf2 hg2 s
  simp_rw [hre,←Complex.ofReal_mul,integral_complex_ofReal] at h
  have hreal:=congrArg Complex.re h
  unfold convolution
  simpa [Complex.star_def,mul_comm,Complex.mul_conj,Complex.sq_norm] using hreal

end Outer

section Ambiguity
variable {m:ℕ}
local notation "μ" => (volume : Measure (Pos m))
local notation "ν" => (volume : Measure (Phase m))

def parity (f:Wave m):Wave m:=fun x=>f (-x)
def ambiguity (f g:Wave m)(z:Phase m):ℂ:=amp f (parity g) z

/-- The physical Weyl displacement. Passed phase coordinate p is physical
momentum divided by 2π. -/
def displacement (h:Phase m) (f:Wave m):Wave m:=fun x=>
  phaseChar (x-(1/2:ℝ) • h.fst) h.snd*f (x-h.fst)

def shiftedPureProduct (f:Wave m)(h:Phase m)(z:Phase m):ℂ:=
  amp f f (z-h)*amp f f (-z-h)

theorem parity_memLp {f:Wave m} (hf:MemLp f 2 μ) : MemLp (parity f) 2 μ :=
  hf.comp_measurePreserving (Measure.measurePreserving_neg μ)

theorem displace_memLp {f:Wave m} (hf:MemLp f 2 μ) (h:Phase m) :
    MemLp (displacement h f) 2 μ := by
  have hs : MemLp (fun x=>f (x-h.fst)) 2 μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      hf.comp_measurePreserving (measurePreserving_add_right μ (-h.fst))
  exact phaseChar_memLp_multiply hs (by fun_prop) h.snd

theorem ambiguity_reversal (f g:Wave m) (z:Phase m) :
    star (ambiguity g f z)=ambiguity f g (-z) := by
  change star (∫ u:Pos m,phaseChar u z.snd*
      (star (g ((1/2:ℝ) • z.fst+u))*f (-((1/2:ℝ) • z.fst-u)))) =
    ∫ u:Pos m,phaseChar u (-z).snd*
      (star (f ((1/2:ℝ) • (-z).fst+u))*g (-((1/2:ℝ) • (-z).fst-u)))
  rw [←integral_star_eq]
  apply integral_congr_ae
  exact Eventually.of_forall fun u=>by
    simp only [star_mul,star_star,WithLp.neg_fst,WithLp.neg_snd,smul_neg,
      phaseChar_conj]
    have h1:-((1/2:ℝ) • z.fst-u)=(-((1/2:ℝ) • z.fst))+u:=by abel
    have h2:-(-((1/2:ℝ) • z.fst)-u)=(1/2:ℝ) • z.fst+u:=by abel
    rw [h1,h2]
    ring

/-- Exact Weyl phase cancellation, not an assumed displacement covariance. -/
theorem displaced_ambiguity (f:Wave m) (h z:Phase m):
    ambiguity (displacement ((1/2:ℝ) • h) f)
      (displacement (-(1/2:ℝ) • h) (parity f)) z=amp f f (z-h) := by
  unfold ambiguity displacement parity amp kernel
  apply integral_congr_ae
  exact Eventually.of_forall fun u=>by
    simp only [WithLp.smul_fst,WithLp.smul_snd,WithLp.neg_fst,WithLp.neg_snd,
      WithLp.sub_fst,WithLp.sub_snd,smul_smul,neg_smul,smul_neg,star_mul,star_star]
    have ha:(1/2:ℝ) • z.fst+u-(1/2:ℝ) • h.fst=(1/2:ℝ) • (z.fst-h.fst)+u:=by module
    have hb:-(-((1/2:ℝ) • z.fst-u)-(-((1/2:ℝ) • h.fst)))=
        (1/2:ℝ) • (z.fst-h.fst)-u:=by module
    rw [hb,ha]
    simp only [phaseChar_conj]
    let a:= (1/2:ℝ) • z.fst+u-(1/2* (1/2):ℝ) • h.fst
    let b:= -((1/2:ℝ) • z.fst-u)-(-((1/2*(1/2):ℝ) • h.fst))
    have hab:a+b=(2:ℝ) • u:=by dsimp [a,b];module
    have hph : phaseChar a (-((1/2:ℝ) • h.snd))*
        phaseChar b (-((1/2:ℝ) • h.snd))=phaseChar u (-h.snd):=by
      rw [←phaseChar_add_left,hab]
      unfold phaseChar
      simp only [inner_smul_left,inner_neg_right,inner_smul_right,RCLike.conj_to_real]
      congr 1
      push_cast
      ring
    change phaseChar u z.snd*
      (star (f ((1/2:ℝ) • (z.fst-h.fst)+u))*phaseChar a (-((1/2:ℝ) • h.snd))*
        (phaseChar b (-((1/2:ℝ) • h.snd))*f ((1/2:ℝ) • (z.fst-h.fst)-u))) =
      phaseChar u (z.snd-h.snd)*(star (f ((1/2:ℝ) • (z.fst-h.fst)+u))*f ((1/2:ℝ) • (z.fst-h.fst)-u))
    have he : phaseChar u (z.snd-h.snd)=phaseChar u z.snd*phaseChar u (-h.snd) :=by
      rw [sub_eq_add_neg,phaseChar_add_right]
    rw [he,←hph]
    ring

end Ambiguity
end
end F16
