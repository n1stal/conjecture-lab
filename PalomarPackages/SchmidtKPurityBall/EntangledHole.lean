module
public import KernelDetector

@[expose] public section
open Matrix Finset Complex Filter
open scoped Topology ComplexOrder ComplexConjugate BigOperators Matrix.Norms.Elementwise
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem chart_cont_q (j:B) (x:A→ℂ) (y:B→ℂ) : Continuous (fun q:A×B→ℂ=>chart q j x y) := by
  apply continuous_pi;intro p
  simp only [chart,prodVec,colForm,contraction,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];fun_prop
theorem chartBP_limit {v:ℕ→A×B→ℂ} {H:ℕ→Matrix (A×B) (A×B) ℂ} {v0:A×B→ℂ} {H0}
    (hv:Tendsto v atTop (𝓝 v0)) (hh:Tendsto H atTop (𝓝 H0)) (hb:∀i,chartBP (v i) (H i)) :
    chartBP v0 H0 := by
  intro j x y
  have hw:=((chart_cont_q j x y).tendsto v0).comp hv
  have he:=((Complex.continuous_re.comp ses_cont_triple).tendsto (H0,chart v0 j x y,chart v0 j x y)).comp
    (hh.prodMk_nhds (hw.prodMk_nhds hw))
  exact ge_of_tendsto' he (fun i=>hb i j x y)
theorem flip_cont : Continuous (SongChen.flip (α:=A) (β:=B)) := by
  apply continuous_pi;intro p;apply continuous_pi;intro r
  change Continuous (fun H:Matrix (A×B) (A×B) ℂ=>H p.swap r.swap);fun_prop
theorem swapV_cont : Continuous (swapV (A:=A) (B:=B)) := by
  apply continuous_pi;intro p;change Continuous (fun v:A×B→ℂ=>v p.swap);fun_prop
theorem isProduct_smul {q:A×B→ℂ} (c:ℂ) (h:isProduct q) : isProduct (c • q) := by
  obtain ⟨x,y,rfl⟩:=h
  refine ⟨c • x,y,?_⟩;ext p;simp [prodVec,mul_assoc]

variable {m n:ℕ}
local notation "M" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ

theorem entangled_hole_not_entangled_limit [Nonempty (Fin m×Fin n)] {q:Fin m×Fin n→ℂ}
    (hq:linf q q=1) (he:¬isProduct q) (X:ℕ→M) (hx:Tendsto X atTop (𝓝 (rayHole q)))
    (hpos:∀i,(X i).PosSemidef) (hn:∀i,¬Separable (X i)) : False := by
  obtain ⟨r,v,v0,σ,_hs,hr,hy,hv,hu0,hk0⟩:=movingKernel hx hpos hq
  obtain ⟨hproject,c,hprod⟩:=same_unit_hole hu0 hq hk0
  have e0:¬isProduct v0 := fun hp=>he (hprod ▸ isProduct_smul c hp)
  choose Z hz using fun i=>kernel_detector (hpos (σ i)) (hn (σ i)) (hr i).1 (hr i).2.1 (hr i).2.2
  obtain ⟨Z0,hz0,τ,hm,hZ⟩:=(isCompact_sphere (0:M) 1).tendsto_subseq (x:=Z)
    (fun i=>show Z i∈Metric.sphere 0 1 from by simpa [Metric.mem_sphere] using (hz i).1)
  have limV:=hv.comp hm.tendsto_atTop
  have limY:=hy.comp hm.tendsto_atTop
  have HZ0:Z0.IsHermitian := Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto hZ
    (Eventually.of_forall (fun i=>(hz (τ i)).2.1))
  have ker:Z0*ᵥv0=0 := by
    apply tendsto_nhds_unique ((mulVec_cont_pair.tendsto (Z0,v0)).comp (hZ.prodMk_nhds limV))
    simpa only [Function.comp_def,fun i=>(hz i).2.2.1] using
      (tendsto_const_nhds (f:=atTop) (x:=(0:Fin m×Fin n→ℂ)))
  have lb:=chartBP_limit limV hZ (fun i=>(hz (τ i)).2.2.2.1)
  have rb:=chartBP_limit ((swapV_cont.tendsto v0).comp limV) ((flip_cont.tendsto Z0).comp hZ)
    (fun i=>(hz (τ i)).2.2.2.2.1)
  have lt0 : ((rayHole v0)*Z0).trace.re≤0 := by
    rw [hproject]
    have ct:Continuous (fun f:M×M=>(f.1*f.2).trace.re) := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply];fun_prop
    exact le_of_tendsto' ((ct.tendsto (rayHole q,Z0)).comp (limY.prodMk_nhds hZ))
      (fun i=>(hz (τ i)).2.2.2.2.2.le)
  have vanish:=face_separates_identity e0 hu0 HZ0 ker lb rb lt0
  simp [vanish,Metric.mem_sphere] at hz0

/-- For every fixed entangled unit vector, its complementary projector has an
actual relative open separable neighborhood among all physical PSD operators.
This is stronger locally than a statement about the PPT or APPT cone. -/
theorem entangled_hole_psd_neighborhood [Nonempty (Fin m×Fin n)] {q:Fin m×Fin n→ℂ}
    (hq:linf q q=1) (he:¬isProduct q) :
    ∀ᶠ X:M in 𝓝 (rayHole q), X.PosSemidef → Separable X := by
  by_contra hn
  have f : ∃ᶠ X:M in 𝓝 (rayHole q), ¬(X.PosSemidef → Separable X) := not_eventually.mp hn
  change ∃ᶠ X:M in 𝓝 (rayHole q), X∈{X:M | ¬(X.PosSemidef → Separable X)} at f
  let : FirstCountableTopology M := inferInstanceAs (FirstCountableTopology ((Fin m×Fin n)→(Fin m×Fin n)→ℂ))
  obtain ⟨X,hall,hx⟩:=mem_closure_iff_seq_limit.mp f.mem_closure
  apply entangled_hole_not_entangled_limit hq he X hx
  · intro i;exact (Classical.not_imp.mp (hall i)).1
  · intro i;exact (Classical.not_imp.mp (hall i)).2

#print axioms entangled_hole_psd_neighborhood
end
end PPTBoundary
