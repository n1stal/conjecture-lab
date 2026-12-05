module
public import WrongLimitCrossing
public import WrongLimitPeaks
public import WrongLimitRows
public import WrongLimitDistribution
public import WrongLimitCategory
public import WrongLimitMeasure

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Polynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical Polynomial ENNReal

private theorem eventual_bound_to_global (X:Rows) (f:C(Interval,ℝ))
    (h:∀ᶠ n:ℕ in atTop,∀ x:Interval,
        |(interpolate X f n).eval (x:ℝ)|≤7) :
    ∃ M:ℝ,∀ n (x:Interval),|(interpolate X f n).eval (x:ℝ)|≤M := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let B : ℕ→ℝ := fun n=>‖(interpolate X f n).toContinuousMapOn Interval‖
  let M : ℝ := 7+∑ n∈Finset.range N,B n
  have hsum : 0≤∑ n∈Finset.range N,B n :=
    Finset.sum_nonneg (fun n _ => norm_nonneg _)
  refine ⟨M,fun n x=>?_⟩
  by_cases hn:N≤n
  · exact (hN n hn x).trans (by dsimp [M]; linarith)
  · have hmem : n∈Finset.range N := Finset.mem_range.mpr (by omega)
    have hs : B n≤∑ k∈Finset.range N,B k :=
      Finset.single_le_sum (f:=B) (fun k _=>norm_nonneg _) hmem
    have hx : |(interpolate X f n).eval (x:ℝ)|≤B n := by
      simpa [B,Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm ((interpolate X f n).toContinuousMapOn Interval) x
    exact hx.trans (hs.trans (by dsimp [M]; linarith))

private theorem actual_ae_limit (X:Rows) (f:C(Interval,ℝ)) (P:ℕ→Polynomial ℝ)
    (U:ℕ→Set ℝ) (b:ℕ→ℕ) (hb:Tendsto b atTop atTop)
    (hEq:∀ᶠ n:ℕ in atTop,interpolate X f n=P (b n))
    (hU:∀ j,volume (U j)≤ENNReal.ofReal ((1/2:ℝ)^(j+1)))
    (hsmall:∀ j (x:Interval),(x:ℝ)∉U j→|(P j).eval (x:ℝ)|≤(1/2:ℝ)^(j+1)) :
    ∀ᵐ x:ℝ ∂volume,x∈Set.Icc (-1:ℝ) 1→
      Tendsto (fun n:ℕ=>(interpolate X f n).eval x) atTop (𝓝 0) := by
  have hp : Tendsto (fun j:ℕ=>(1/2:ℝ)^(j+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1/2:ℝ)<1)).mul_const (1/2:ℝ)
  have hpb := hp.comp hb
  filter_upwards [ae_eventually_outside U hU] with x hx hxI
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hout : ∀ᶠ n:ℕ in atTop,x∉U (b n) := hb.eventually hx
  have hpow : ∀ᶠ n:ℕ in atTop,(1/2:ℝ)^(b n+1)<ε :=
    hpb (Iio_mem_nhds hε)
  filter_upwards [hEq,hout,hpow] with n hn hno he
  rw [Real.dist_eq,sub_zero,hn]
  exact (hsmall (b n) ⟨x,hxI⟩ hno).trans_lt he

/-- Strong nondegenerate negative answer to Turán's question recorded
by Erdős (1980, p.390): a single positive continuous function has
bounded actual Lagrange interpolants with the wrong limit a.e.,
even for globally distinct, dense and uniformly distributed nodes. -/
theorem turan_erdos1980_wrong_limit_dense_uniform :
    ∃ (f:C(Interval,ℝ)) (X:Rows) (M:ℝ),
      (∀ x,1<f x ∧ f x<3) ∧
      (∀ n i,-1<(X n i:ℝ) ∧ (X n i:ℝ)<1) ∧
      Function.Injective (fun z : Σ n:ℕ,Fin (n+1)=>X z.1 z.2) ∧
      rows_mesh X ∧ rows_uniform X ∧
      (∀ n,empiricalMeasure X n Set.univ=1) ∧
      (∀ a∈Set.Icc (-1:ℝ) 1,
        Tendsto (fun n:ℕ=>(empiricalMeasure X n (Set.Iic a)).toReal)
          atTop (𝓝 ((a+1)/2))) ∧
      (∀ n (x:Interval),|(interpolate X f n).eval (x:ℝ)|≤M) ∧
      (∀ᵐ x:ℝ ∂volume,x∈Set.Icc (-1:ℝ) 1→
        Tendsto (fun n:ℕ=>(interpolate X f n).eval x) atTop (𝓝 0)) ∧
      volume (wrongReal X f)=2 ∧ IsMeagre (wrongLimitSet X f) := by
  obtain ⟨f,hf,hcross⟩ := exists_positive_crossing
  obtain ⟨P,U,hgrid,hU,hsmall,hbound⟩ := exists_peak_polynomials f hf
  obtain ⟨b,X,hb,hinter,hglobal,he⟩ :=
    exists_block_rows f hcross P hgrid (fun j=>1/((j+1:ℕ):ℝ))
      (fun _=>by positivity)
  have hX := row_injective_of_global hglobal
  have hsize : ∀ᶠ n:ℕ in atTop,b n≤n ∧ (b n+1)^2≤n+1 :=
    he.mono (fun _ h=>⟨h.1,h.2.1⟩)
  have hclose : ∀ᶠ n:ℕ in atTop,∀ i:Fin (n+1),
      dist (X n i) (grid (b n) (centerIndex (b n) n i)) <
        1/((b n+1:ℕ):ℝ) := he.mono (fun _ h i=>(h.2.2.2 i).2)
  obtain ⟨hmesh,hunif⟩ := distribution_of_grid X b hb hsize hclose
  have hEq : ∀ᶠ n:ℕ in atTop,interpolate X f n=P (b n) := by
    filter_upwards [he] with n hn
    exact interpolate_eq_of_degree (hX n) (P (b n)) hn.2.2.1
      (fun i=>(hn.2.2.2 i).1)
  have hB : ∀ᶠ n:ℕ in atTop,∀ x:Interval,
      |(interpolate X f n).eval (x:ℝ)|≤7 := by
    filter_upwards [hEq] with n hn x
    rw [hn]
    exact hbound (b n) x
  obtain ⟨M,hM⟩ := eventual_bound_to_global X f hB
  have hAE := actual_ae_limit X f P U b hb hEq (fun j=>(hU j).2) hsmall
  refine ⟨f,X,M,hf,hinter,hglobal,hmesh,hunif,empiricalMeasure_probability X,
    empiricalMeasure_uniform_cdf hunif,hM,hAE,
    wrongReal_full_measure (fun x=>(hf x).1) hAE,wrongLimitSet_meagre hX hmesh⟩

/-- Literal p.390 measure-zero question, in its arbitrary triangular
point-group formulation, is false. The wrong set has measure two. -/
theorem turan_erdos1980_wrong_limit_negative :
    ∃ (f:C(Interval,ℝ)) (X:Rows),
      (∀ n i,-1<(X n i:ℝ) ∧ (X n i:ℝ)<1) ∧
      (∀ n,Function.Injective (X n)) ∧ volume (wrongReal X f)=2 := by
  obtain ⟨f,X,M,hf,hinter,hglobal,hm,hu,hprob,hcdf,hM,hAE,hwrong,hcat⟩ :=
    turan_erdos1980_wrong_limit_dense_uniform
  exact ⟨f,X,hinter,row_injective_of_global hglobal,hwrong⟩

#print axioms awaySet_meagre
#print axioms wrongLimitSet_meagre
#print axioms turan_erdos1980_wrong_limit_dense_uniform
#print axioms turan_erdos1980_wrong_limit_negative

end TuranErdos1980
