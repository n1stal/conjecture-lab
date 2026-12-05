module
public import GHRAEntropyFiniteEnergy
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
variable {K : Set ℂ}

/-- A probability law constrained to a closed good subset of the same
root-space subtype. This avoids replacing the ambient root set or assuming
anything about the capacity of the good set. -/
def constrainedLogEnergy (G:Set K) : EReal :=
  ⨆ ν : {ν : ProbabilityMeasure K // (ν:Measure K) G=1},
    extendedLogEnergy (ν.1:Measure K)

theorem exists_closed_energy_maximizer (hK:IsCompact K) (hne:K.Nonempty)
    (G:Set K) (hG:IsClosed G) (lam₀:ProbabilityMeasure K)
    (hLamG:(lam₀:Measure K) G=1) (hLamnull:NullSingletonClass (lam₀:Measure K))
    (hLamint:Integrable (fun xy:K×K=>logKernel xy.1 xy.2)
      ((lam₀:Measure K).prod (lam₀:Measure K))) :
    ∃ (ω:ProbabilityMeasure K) (I:ℝ),
      (ω:Measure K) G=1 ∧ NullSingletonClass (ω:Measure K) ∧
      Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((ω:Measure K).prod (ω:Measure K)) ∧
      I=logEnergy (ω:Measure K) ∧
      ∀ ν:ProbabilityMeasure K, (ν:Measure K) G=1 → extendedLogEnergy (ν:Measure K)≤(I:EReal) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : NullSingletonClass (lam₀:Measure K) := hLamnull
  obtain ⟨B,hB,hlog,htrunc⟩:=exists_kernel_upper hK hne
  let M := constrainedLogEnergy G
  have hupper : M ≤ (B:EReal) := by
    unfold M constrainedLogEnergy
    apply iSup_le
    intro ν
    apply (extendedLogEnergy_le_trunc (ν.1:Measure K) 0).trans
    apply EReal.coe_le_coe_iff.mpr
    unfold truncEnergy
    let ν₀ : Measure K := ν.1
    letI : IsProbabilityMeasure ν₀ := inferInstance
    have hi : Integrable (fun xy:K×K=>truncKernel 0 xy.1 xy.2) (ν₀.prod ν₀) :=
      (continuous_truncKernel 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ _xy:K×K,B ∂(ν₀.prod ν₀) := integral_mono hi (integrable_const _) (fun xy=>htrunc 0 _ _)
      _ = B := by rw [integral_const,probReal_univ,one_smul]
  have hlower : (logEnergy (lam₀:Measure K):EReal) ≤ M := by
    rw [← extendedLogEnergy_eq_logEnergy hK hne (lam₀:Measure K) hLamint]
    exact le_iSup (fun ν : {ν : ProbabilityMeasure K // (ν:Measure K) G=1} =>
      extendedLogEnergy (ν.1:Measure K)) ⟨lam₀,hLamG⟩
  have htop : M≠⊤ := ((lt_of_le_of_lt hupper (EReal.coe_lt_top B))).ne
  have hbot : M≠⊥ := ((EReal.bot_lt_coe _).trans_le hlower).ne'
  let I : ℝ := M.toReal
  have hI : (I:EReal)=M := EReal.coe_toReal htop hbot
  have happrox (n:ℕ) : ∃ ν : {ν : ProbabilityMeasure K // (ν:Measure K) G=1},
      ((I-1/((n:ℝ)+1):ℝ):EReal) < extendedLogEnergy (ν.1:Measure K) := by
    apply lt_iSup_iff.mp
    change ((I-1/((n:ℝ)+1):ℝ):EReal)<M
    rw [←hI]
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (by positivity))
  choose π hπ using happrox
  let seq : ℕ→ProbabilityMeasure K := fun n=>(π n).1
  obtain ⟨ω,φ,hφ,hlim⟩:=CompactSpace.tendsto_subseq seq
  have hωG : (ω:Measure K) G=1 := by
    have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hG
    have he : (fun n:ℕ=>((seq (φ n)):Measure K) G) = fun _=>(1:ℝ≥0∞) := by
      funext n
      exact (π (φ n)).2
    change (Filter.limsup (fun n:ℕ=>((seq (φ n)):Measure K) G) atTop)≤(ω:Measure K) G at hh
    rw [he,Filter.limsup_const] at hh
    exact le_antisymm (calc
      (ω:Measure K) G ≤ (ω:Measure K) Set.univ := measure_mono (Set.subset_univ G)
      _ = 1 := measure_univ) hh
  have htr (R:ℕ) : I ≤ truncEnergy (ω:Measure K) R := by
    have hlower : Tendsto (fun n:ℕ=>I-1/((n:ℝ)+1)) atTop (𝓝 I) := by
      simpa using (tendsto_const_nhds (x:=I)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    apply le_of_tendsto_of_tendsto (hlower.comp hφ.tendsto_atTop)
      ((continuous_truncEnergy hK R).continuousAt.tendsto.comp hlim)
    apply Eventually.of_forall
    intro n
    exact (EReal.coe_lt_coe_iff.mp ((hπ (φ n)).trans_le
      (extendedLogEnergy_le_trunc (seq (φ n):Measure K) R))).le
  let μ : Measure K := ω
  letI : IsProbabilityMeasure μ := inferInstance
  obtain ⟨hnull,hint,hIle⟩:=finite_log_of_trunc_ge hK hne μ htr
  letI : NullSingletonClass μ := hnull
  have hωmax : extendedLogEnergy μ ≤ M :=
    le_iSup (fun ν : {ν : ProbabilityMeasure K // (ν:Measure K) G=1} =>
      extendedLogEnergy (ν.1:Measure K)) ⟨ω,hωG⟩
  rw [extendedLogEnergy_eq_logEnergy hK hne μ hint,←hI] at hωmax
  have hIeq : I=logEnergy μ := le_antisymm hIle (EReal.coe_le_coe_iff.mp hωmax)
  refine ⟨ω,I,hωG,hnull,hint,hIeq,?_⟩
  intro ν hν
  rw [hI]
  exact le_iSup (fun ν : {ν : ProbabilityMeasure K // (ν:Measure K) G=1} =>
    extendedLogEnergy (ν.1:Measure K)) ⟨ν,hν⟩

/-- First variation of the literal finite logarithmic energy with the
same closed-set support constraint. All three pair integrals must exist. -/
theorem closed_energy_cross_le (hK:IsCompact K) (hne:K.Nonempty)
    (G:Set K) (μ ν:ProbabilityMeasure K)
    (hμG:(μ:Measure K) G=1) (hνG:(ν:Measure K) G=1)
    (hmnull:NullSingletonClass (μ:Measure K)) (hnnull:NullSingletonClass (ν:Measure K))
    (hmm:Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((μ:Measure K).prod (μ:Measure K)))
    (hnn:Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((ν:Measure K).prod (ν:Measure K)))
    (hmn:Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((μ:Measure K).prod (ν:Measure K)))
    (hmax:∀ π:ProbabilityMeasure K, (π:Measure K) G=1 →
      extendedLogEnergy (π:Measure K)≤(logEnergy (μ:Measure K):EReal)) :
    mixedLogEnergy (μ:Measure K) (ν:Measure K) ≤ logEnergy (μ:Measure K) := by
  let m : Measure K := μ
  let n : Measure K := ν
  letI : IsProbabilityMeasure m := inferInstance
  letI : IsProbabilityMeasure n := inferInstance
  letI : NullSingletonClass m := hmnull
  letI : NullSingletonClass n := hnnull
  let k : K×K→ℝ := fun xy=>logKernel xy.1 xy.2
  have hnm : Integrable k (n.prod m) := by
    apply hmn.swap.congr
    exact Eventually.of_forall (fun xy=>by simp [k,Function.comp_def,logKernel_comm xy.2 xy.1])
  let I := logEnergy m
  let J := mixedLogEnergy m n
  let E := logEnergy n
  let H := I-2*J+E
  change J≤I
  by_contra! hJ
  let t : ℝ := min (1/2) ((J-I)/(|H|+1))
  have ht : 0<t := lt_min (by norm_num) (div_pos (sub_pos.mpr hJ) (by positivity))
  have ht2 : t≤1/2 := min_le_left _ _
  have htH : t*|H|<J-I := by
    have hh := (le_div_iff₀ (show 0 < |H|+1 by positivity)).mp
      (show t≤(J-I)/(|H|+1) from min_le_right _ _)
    nlinarith
  let c := 1-t
  have hc : 0≤c := by dsimp [c]; linarith
  let u := ENNReal.ofReal c
  let v := ENNReal.ofReal t
  let q : Measure K := u • m+v • n
  have hu : u≠∞ := ENNReal.ofReal_ne_top
  have hv : v≠∞ := ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (u • m) := m.smul_finite hu
  letI : IsFiniteMeasure (v • n) := n.smul_finite hv
  have hsum : u+v=1 := by
    dsimp [u,v]
    rw [← ENNReal.ofReal_add hc ht.le]
    have he : c+t=1 := by dsimp [c]; ring
    rw [he,ENNReal.ofReal_one]
  have hqpr : IsProbabilityMeasure q := by
    constructor
    dsimp [q]
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,hsum]
  letI : IsProbabilityMeasure q := hqpr
  have hqG : q G=1 := by
    dsimp [q,m,n]
    simp only [Measure.add_apply,Measure.smul_apply,hμG,hνG,smul_eq_mul,mul_one,hsum]
  letI : NullSingletonClass q := by
    constructor
    intro x
    simp [q,Measure.add_apply,Measure.smul_apply]
  have hP : q.prod q =
      (u • (u • m.prod m)+u • (v • m.prod n))+
      (v • (u • n.prod m)+v • (v • n.prod n)) := by
    dsimp [q]
    rw [Measure.add_prod,Measure.prod_add,Measure.prod_add]
    simp only [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,mul_comm]
  have h00 := (hmm.smul_measure hu).smul_measure hu
  have h01 := (hmn.smul_measure hv).smul_measure hu
  have h10 := (hnm.smul_measure hu).smul_measure hv
  have h11 := (hnn.smul_measure hv).smul_measure hv
  have hqint : Integrable k (q.prod q) := by
    rw [hP]
    exact (h00.add_measure h01).add_measure (h10.add_measure h11)
  have hquad : logEnergy q = I+2*t*(J-I)+t^2*H := by
    unfold logEnergy
    rw [hP,integral_add_measure (h00.add_measure h01) (h10.add_measure h11),
      integral_add_measure h00 h01,integral_add_measure h10 h11]
    simp only [integral_smul_measure,smul_eq_mul]
    have h00' : (∫ xy:K×K,k xy∂(m.prod m))=I := rfl
    have h01' : (∫ xy:K×K,k xy∂(m.prod n))=J := rfl
    have h10' : (∫ xy:K×K,k xy∂(n.prod m))=J := mixedLogEnergy_comm n m
    have h11' : (∫ xy:K×K,k xy∂(n.prod n))=E := rfl
    change u.toReal*(u.toReal*(∫xy,k xy∂(m.prod m)))+
      u.toReal*(v.toReal*(∫xy,k xy∂(m.prod n)))+
      (v.toReal*(u.toReal*(∫xy,k xy∂(n.prod m)))+
      v.toReal*(v.toReal*(∫xy,k xy∂(n.prod n)))) = _
    rw [h00',h01',h10',h11']
    simp only [u,v,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal ht.le]
    dsimp [c,H]
    ring
  let π : ProbabilityMeasure K := ⟨q,hqpr⟩
  have hle := hmax π hqG
  change extendedLogEnergy q≤(I:EReal) at hle
  rw [extendedLogEnergy_eq_logEnergy hK hne q hqint,hquad] at hle
  have hle' := EReal.coe_le_coe_iff.mp hle
  have hpos1 : -(t^2*|H|)≤t^2*H := by
    have hh:=mul_le_mul_of_nonneg_left (neg_abs_le H) (sq_nonneg t)
    nlinarith only [hh]
  have hpos2 : t^2*|H|<t*(J-I) := by
    have hh:=mul_lt_mul_of_pos_left htH ht
    nlinarith only [hh]
  have hpos3 : 0<t*(J-I) := mul_pos ht (sub_pos.mpr hJ)
  linarith only [hle',hpos1,hpos2,hpos3]

/-- A maximizing constrained law has constant potential at almost every
one of its own points, via bounded restrictions and the first variation. -/
theorem closed_energy_equilibrium_ae (hK:IsCompact K) (hne:K.Nonempty)
    (G:Set K)(hG:IsClosed G)(μ:ProbabilityMeasure K)
    (hμG:(μ:Measure K) G=1) (hnull:NullSingletonClass (μ:Measure K))
    (hint:Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((μ:Measure K).prod (μ:Measure K)))
    (hmax:∀π:ProbabilityMeasure K,(π:Measure K) G=1→
      extendedLogEnergy (π:Measure K)≤(logEnergy (μ:Measure K):EReal)) :
    ∀ᵐ x ∂(μ:Measure K), extendedLogPotential (μ:Measure K) x=(logEnergy (μ:Measure K):EReal) := by
  let m : Measure K := μ
  letI : IsProbabilityMeasure m := inferInstance
  letI : NullSingletonClass m := hnull
  let I := logEnergy m
  have hU : Integrable (logPotential m) m := hint.integral_prod_left
  have hmean : (∫ x,logPotential m x∂m)=I := by
    unfold I logPotential logEnergy
    exact (integral_prod _ hint).symm
  have hUle : ∀ᵐ x ∂m, logPotential m x≤I := by
    by_contra hbad
    let A : Set K := {x|I<logPotential m x}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_logPotential m)
    have hmass : m A≠0 := by
      intro hz
      apply hbad
      rw [ae_iff]
      simpa only [not_le] using hz
    have hpos : 0 < ∫ x in A,(logPotential m x-I)∂m := by
      let f : K→ℝ := fun x=>logPotential m x-I
      have hAs : {x:K|0<f x}=A := by ext x; simp [f,A,sub_pos]
      have hf : IntegrableOn f {x|0<f x} m := (hU.sub (integrable_const _)).integrableOn
      have hh:=setIntegral_gt_gt (R:=0) (by norm_num) hf (by rwa [hAs])
      simpa only [zero_mul,mul_zero,hAs,f] using hh
    let a := (m A)⁻¹
    let n : Measure K := a • m.restrict A
    have hata : a≠∞ := ENNReal.inv_ne_top.mpr hmass
    have hnprob : IsProbabilityMeasure n := by
      constructor
      dsimp [n,a]
      rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
      exact ENNReal.inv_mul_cancel hmass (measure_ne_top _ _)
    letI : IsProbabilityMeasure n := hnprob
    have hnnul : NullSingletonClass n := by
      constructor
      intro x
      dsimp only [n]
      rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x)]
      have hz : m (({x}:Set K) ∩ A)=0 := measure_mono_null inter_subset_left (measure_singleton x)
      rw [hz,smul_zero]
    letI : NullSingletonClass n := hnnul
    have hac : n ≪ m := Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    have hmG : ∀ᵐ x ∂m, x∈G := (mem_ae_iff_prob_eq_one hG.measurableSet).mpr hμG
    have hnG : n G=1 := (mem_ae_iff_prob_eq_one hG.measurableSet).mp (hac.ae_le hmG)
    let k : K×K→ℝ := fun xy=>logKernel xy.1 xy.2
    have hmn : Integrable k (m.prod n) := by
      dsimp [n]
      rw [Measure.prod_smul_right]
      exact (hint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).smul_measure hata
    have hnn : Integrable k (n.prod n) := by
      dsimp [n]
      rw [Measure.prod_smul_left,Measure.prod_smul_right]
      exact ((hint.mono_measure (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self)).smul_measure hata).smul_measure hata
    let π : ProbabilityMeasure K := ⟨n,hnprob⟩
    have hcross := closed_energy_cross_le hK hne G μ π hμG hnG hnull hnnul hint hnn hmn hmax
    change mixedLogEnergy m n≤I at hcross
    rw [mixedLogEnergy_comm m n] at hcross
    have hnm : Integrable k (n.prod m) := by
      apply hmn.swap.congr
      exact Eventually.of_forall (fun xy=>by simp [k,Function.comp_def,logKernel_comm xy.2 xy.1])
    rw [mixedLogEnergy_eq_integral m n hnm] at hcross
    have hUn : Integrable (logPotential m) n := hnm.integral_prod_left
    have hi : (∫ x, (logPotential m x-I)∂n)≤0 := by
      rw [integral_sub hUn (integrable_const _),integral_const,probReal_univ,one_smul]
      exact sub_nonpos.mpr hcross
    change (∫ x,(logPotential m x-I)∂(a • m.restrict A))≤0 at hi
    rw [integral_smul_measure,smul_eq_mul] at hi
    have ha : 0<a.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hata
    exact (not_le_of_gt (mul_pos ha hpos)) hi
  have hnonneg : ∀ᵐ x ∂m, 0≤I-logPotential m x := hUle.mono fun _ hx=>sub_nonneg.mpr hx
  have hi : Integrable (fun x=>I-logPotential m x) m := (integrable_const I).sub hU
  have hz : (∫ x,(I-logPotential m x)∂m)=0 := by
    rw [integral_sub (integrable_const I) hU,integral_const,probReal_univ,one_smul,hmean,sub_self]
  have he : (fun x=>I-logPotential m x)=ᵐ[m] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hz
  filter_upwards [he,hint.prod_right_ae] with x hx hi
  have hEq : logPotential m x=I := (sub_eq_zero.mp hx).symm
  rw [extendedLogPotential_eq_logPotential hK hne m (measure_singleton x) hi,hEq]

/-- The complete finite-energy constrained equilibrium package: the true
maximum, constant potential almost everywhere, and first variation against
any finite-energy competitor with the same closed-set support constraint. -/
theorem exists_closed_equilibrium (hK:IsCompact K) (hne:K.Nonempty)
    (G:Set K) (hG:IsClosed G) (lam₀:ProbabilityMeasure K)
    (hLamG:(lam₀:Measure K) G=1) (hLamnull:NullSingletonClass (lam₀:Measure K))
    (hLamint:Integrable (fun xy:K×K=>logKernel xy.1 xy.2)
      ((lam₀:Measure K).prod (lam₀:Measure K))) :
    ∃ (ω:ProbabilityMeasure K) (I:ℝ),
      (ω:Measure K) G=1 ∧ NullSingletonClass (ω:Measure K) ∧
      Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((ω:Measure K).prod (ω:Measure K)) ∧
      I=logEnergy (ω:Measure K) ∧
      (∀ᵐ x ∂(ω:Measure K),extendedLogPotential (ω:Measure K) x=(I:EReal)) ∧
      ∀ ν:ProbabilityMeasure K, (ν:Measure K) G=1 → NullSingletonClass (ν:Measure K) →
        Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((ν:Measure K).prod (ν:Measure K)) →
        Integrable (fun xy:K×K=>logKernel xy.1 xy.2) ((ω:Measure K).prod (ν:Measure K)) →
        mixedLogEnergy (ω:Measure K) (ν:Measure K)≤I := by
  obtain ⟨ω,I,hωG,hnull,hint,hI,hmax⟩:=exists_closed_energy_maximizer hK hne G hG lam₀ hLamG hLamnull hLamint
  have hmax' (ν:ProbabilityMeasure K) (hν:(ν:Measure K) G=1) :
      extendedLogEnergy (ν:Measure K)≤(logEnergy (ω:Measure K):EReal) := by
    rw [←hI]
    exact hmax ν hν
  have hEq:=closed_energy_equilibrium_ae hK hne G hG ω hωG hnull hint hmax'
  refine ⟨ω,I,hωG,hnull,hint,hI,?_,?_⟩
  · simpa only [hI] using hEq
  · intro ν hνG hνnull hνint hων
    rw [hI]
    exact closed_energy_cross_le hK hne G ω ν hωG hνG hnull hνnull hint hνint hων hmax'

#print axioms exists_closed_equilibrium
end GHRAOne
