module
public import NLFTQuadratic
public import NLFTL2Finite

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def pairAdd (p q:LoopPair):LoopPair := ⟨p.a+q.a,p.b+q.b⟩
def pairScale (r:ℝ)(p:LoopPair):LoopPair := ⟨scalar (r:ℂ)*p.a,scalar (r:ℂ)*p.b⟩

lemma pairNorm_add_le (p q:LoopPair):
    pairNorm (pairAdd p q)≤pairNorm p+pairNorm q := by
  change Wnorm (p.a+q.a)+Wnorm (p.b+q.b)≤Wnorm p.a+Wnorm p.b+(Wnorm q.a+Wnorm q.b)
  linarith [Wnorm_add p.a q.a,Wnorm_add p.b q.b]

lemma pairNorm_sub_le (p q:LoopPair):
    pairNorm (pairSub p q)≤pairNorm p+pairNorm q := by
  change Wnorm (p.a-q.a)+Wnorm (p.b-q.b)≤Wnorm p.a+Wnorm p.b+(Wnorm q.a+Wnorm q.b)
  linarith [Wnorm_sub p.a q.a,Wnorm_sub p.b q.b]

lemma pairNorm_scale_le (r:ℝ)(p:LoopPair):
    pairNorm (pairScale r p)≤|r| *pairNorm p := by
  have ha:=Wnorm_scalar_mul_le (r:ℂ) p.a
  have hb:=Wnorm_scalar_mul_le (r:ℂ) p.b
  rw [Complex.norm_real,Real.norm_eq_abs] at ha hb
  change Wnorm (scalar (r:ℂ)*p.a)+Wnorm (scalar (r:ℂ)*p.b)≤|r| *(Wnorm p.a+Wnorm p.b)
  linarith

lemma pairMul_scale (s:Mode)(r t:ℝ)(p q:LoopPair):
    pairMul s (pairScale r p) (pairScale t q)=pairScale (r*t) (pairMul s p q) := by
  have ht:star (t:ℂ)=(t:ℂ):=by simp
  apply loop_ext <;> simp only [pairScale,pairMul,reflect_mul,reflect_scalar,ht,Complex.ofReal_mul] <;> rw [←scalar_mul_scalar (r:ℂ) (t:ℂ)] <;> ring

lemma pairScale_sub_decomp (r:ℝ)(p q:LoopPair):
    pairSub (pairScale r p) q=
      pairAdd (pairScale r (pairSub p q)) (pairScale (r-1) q) := by
  apply loop_ext <;> simp [pairScale,pairSub,pairAdd,Complex.ofReal_sub] <;> ring

def rawPulse (k:ℤ)(c:ℂ):LoopPair := ⟨1,mono k c⟩
def rawBlock (F:ℤ→ℂ)(lo:ℤ):ℕ→LoopPair
  | 0=>pairOne
  | n+1=>pairMul .compact (rawBlock F lo n) (rawPulse (lo+(n:ℤ)) (F (lo+(n:ℤ))))

@[simp] lemma rawBlock_zero (F:ℤ→ℂ)(lo:ℤ):rawBlock F lo 0=pairOne:=rfl
lemma rawBlock_succ (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    rawBlock F lo (n+1)=pairMul .compact (rawBlock F lo n) (rawPulse (lo+(n:ℤ)) (F (lo+(n:ℤ)))):=rfl

@[simp] lemma rawPulse_norm (k:ℤ)(c:ℂ):pairNorm (rawPulse k c)=1+‖c‖:=by
  simp [rawPulse,pairNorm,Wnorm_mono]

lemma transfer_as_raw (k:ℤ)(c:ℂ):
    transfer .compact k c=pairScale (normalizer .compact c) (rawPulse k c) := by
  apply loop_ext <;> simp [transfer,pairScale,rawPulse,scalar,mono_mul_mono]

theorem block_as_raw (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    block .compact F lo n=pairScale (normalizerProduct .compact F lo n) (rawBlock F lo n) := by
  induction n with
  | zero => apply loop_ext <;> simp [pairScale,pairOne]
  | succ n ih =>
    rw [block_succ,normalizerProduct_succ,rawBlock_succ,ih,transfer_as_raw,pairMul_scale]

def rawLinear (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):LoopPair := ⟨1,polyPart F lo n⟩
def rawQuadratic (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):LoopPair := ⟨1+quadPart F lo n,polyPart F lo n⟩
def rawResidual (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):LoopPair :=
  pairSub (rawBlock F lo n) (rawQuadratic F lo n)

lemma rawResidual_succ (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    rawResidual F lo (n+1)=
      pairAdd (pairMul .compact (rawResidual F lo n) (rawPulse (lo+(n:ℤ)) (F (lo+(n:ℤ)))))
        ⟨0,quadPart F lo n*mono (lo+(n:ℤ)) (F (lo+(n:ℤ)))⟩ := by
  apply loop_ext
  · simp only [rawResidual,rawQuadratic,rawBlock_succ,pairSub,pairAdd,pairMul,rawPulse,
      signL_compact,reflect_one,mul_one,quadPart_succ,polyPart_succ]
    ring
  · simp only [rawResidual,rawQuadratic,rawBlock_succ,pairSub,pairAdd,pairMul,rawPulse,
      signL_compact,reflect_one,mul_one,quadPart_succ,polyPart_succ]
    ring

lemma rawResidual_bound (F:ℤ→ℂ)(lo:ℤ)(N:ℕ)(c η:ℝ)(hc:0≤c)(hη:0≤η)
    (hF:∀ i:ℕ,i<N→‖F (lo+(i:ℤ))‖≤c)
    (hQ:∀ n:ℕ,n≤N→Wnorm (quadPart F lo n)≤η):
    ∀ n:ℕ,n≤N→pairNorm (rawResidual F lo n)≤η*((1+c)^n-1) := by
  intro n
  induction n with
  | zero =>
    intro hn
    simp [rawResidual,rawQuadratic,pairSub,pairOne,pairNorm]
  | succ n ih =>
    intro hn
    have hi:=ih (by omega)
    have hf:=hF n (by omega)
    have hq:=hQ n (by omega)
    have hp:0≤(1+c)^n-1:=by
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have ht:pairNorm (⟨0,quadPart F lo n*mono (lo+(n:ℤ)) (F (lo+(n:ℤ)))⟩:LoopPair)≤η*c := by
      change Wnorm 0+Wnorm (quadPart F lo n*mono (lo+(n:ℤ)) (F (lo+(n:ℤ))))≤_
      rw [Wnorm_zero,zero_add]
      refine (Wnorm_mul _ _).trans ?_
      rw [Wnorm_mono]
      exact mul_le_mul hq hf (norm_nonneg _) hη
    rw [rawResidual_succ]
    calc
      _ ≤ pairNorm (pairMul .compact (rawResidual F lo n) (rawPulse (lo+(n:ℤ)) (F (lo+(n:ℤ)))))+
          pairNorm (⟨0,quadPart F lo n*mono (lo+(n:ℤ)) (F (lo+(n:ℤ)))⟩:LoopPair):=pairNorm_add_le _ _
      _ ≤ pairNorm (rawResidual F lo n)*(1+‖F (lo+(n:ℤ))‖)+η*c := by
        apply add_le_add _ ht
        simpa using pairNorm_mul_le .compact (rawResidual F lo n) (rawPulse (lo+(n:ℤ)) (F (lo+(n:ℤ))))
      _ ≤ (η*((1+c)^n-1))*(1+c)+η*c := by
        exact add_le_add (mul_le_mul hi (by linarith) (by positivity) (mul_nonneg hη hp)) le_rfl
      _ = _ := by rw [pow_succ];ring

lemma rawLinear_error_decomp (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    pairSub (rawBlock F lo n) (rawLinear F lo n)=
      pairAdd (rawResidual F lo n) ⟨quadPart F lo n,0⟩ := by
  apply loop_ext <;> simp [rawLinear,rawResidual,rawQuadratic,pairSub,pairAdd] <;> ring

theorem rawBlock_approx (F:ℤ→ℂ)(lo:ℤ)(N:ℕ)(c η:ℝ)(hc:0≤c)(hη:0≤η)
    (hF:∀ i:ℕ,i<N→‖F (lo+(i:ℤ))‖≤c)
    (hQ:∀ n:ℕ,n≤N→Wnorm (quadPart F lo n)≤η):
    pairNorm (pairSub (rawBlock F lo N) (rawLinear F lo N))≤η*(1+c)^N := by
  rw [rawLinear_error_decomp]
  refine (pairNorm_add_le _ _).trans ?_
  have h:=rawResidual_bound F lo N c η hc hη hF hQ N le_rfl
  change pairNorm (rawResidual F lo N)+(Wnorm (quadPart F lo N)+Wnorm 0)≤_
  rw [Wnorm_zero,add_zero]
  linarith [hQ N le_rfl]

lemma uniform_mass_le (F:ℤ→ℂ)(lo:ℤ)(N:ℕ)(c:ℝ)
    (hF:∀ i:ℕ,i<N→‖F (lo+(i:ℤ))‖≤c):
    blockMass F lo N≤(N:ℝ)*c := by
  unfold blockMass
  calc
    _ ≤ ∑ _i ∈ Finset.range N,c:=by apply Finset.sum_le_sum;intro i hi;exact hF i (Finset.mem_range.mp hi)
    _ = _:=by simp [nsmul_eq_mul]

lemma uniform_energy_le (F:ℤ→ℂ)(lo:ℤ)(N:ℕ)(c:ℝ)(hc:0≤c)
    (hF:∀ i:ℕ,i<N→‖F (lo+(i:ℤ))‖≤c):
    blockEnergy F lo N≤(N:ℝ)*c^2 := by
  unfold blockEnergy
  calc
    _ ≤ ∑ _i ∈ Finset.range N,c^2:=by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (norm_nonneg _) (hF i (Finset.mem_range.mp hi)) _
    _ = _:=by simp [nsmul_eq_mul]

/-- A true normalized compact packet is close to its linear Fourier term
if every prefix quadratic cancellation is small. No asymptotic expansion
or approximation is an assumption about the NLFT. -/
theorem block_approx_linear (F:ℤ→ℂ)(lo:ℤ)(N:ℕ)(c η:ℝ)(hc:0≤c)(hη:0≤η)
    (hF:∀ i:ℕ,i<N→‖F (lo+(i:ℤ))‖≤c)
    (hQ:∀ n:ℕ,n≤N→Wnorm (quadPart F lo n)≤η):
    Wnorm ((block .compact F lo N).a-1)+
      Wnorm ((block .compact F lo N).b-polyPart F lo N)≤
      η*Real.exp ((N:ℝ)*c)+(N:ℝ)*c^2*(1+(N:ℝ)*c) := by
  let r:=normalizerProduct .compact F lo N
  let p:=rawBlock F lo N
  let q:=rawLinear F lo N
  have hr:0<r:=normalizerProduct_pos .compact F lo N (fun _=>admissible_compact _)
  have hr1:r≤1:=normalizerProduct_compact_le_one F lo N
  have hE:1-r≤(N:ℝ)*c^2:=(one_sub_product_le_energy F lo N).trans (uniform_energy_le F lo N c hc hF)
  have hq:pairNorm q≤1+(N:ℝ)*c:=by
    change Wnorm 1+Wnorm (polyPart F lo N)≤_
    rw [Wnorm_one]
    linarith [(polyPart_norm_le F lo N).trans (uniform_mass_le F lo N c hF)]
  have hp:pairNorm (pairSub p q)≤η*(1+c)^N:=rawBlock_approx F lo N c η hc hη hF hQ
  have he:(1+c)^N≤Real.exp ((N:ℝ)*c):=by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp c]) _
  change pairNorm (pairSub (block .compact F lo N) q)≤_
  rw [block_as_raw]
  change pairNorm (pairSub (pairScale r p) q)≤_
  rw [pairScale_sub_decomp]
  calc
    _ ≤ pairNorm (pairScale r (pairSub p q))+pairNorm (pairScale (r-1) q):=pairNorm_add_le _ _
    _ ≤ |r| *pairNorm (pairSub p q)+|r-1| *pairNorm q:=add_le_add (pairNorm_scale_le _ _) (pairNorm_scale_le _ _)
    _ ≤ pairNorm (pairSub p q)+(1-r)*pairNorm q := by
      rw [abs_of_pos hr,abs_of_nonpos (sub_nonpos.mpr hr1),neg_sub]
      have hh:=mul_le_mul_of_nonneg_right hr1 (pairNorm_nonneg (pairSub p q))
      linarith
    _ ≤ η*Real.exp ((N:ℝ)*c)+(N:ℝ)*c^2*(1+(N:ℝ)*c) := by
      apply add_le_add
      · exact hp.trans (mul_le_mul_of_nonneg_left he hη)
      · exact mul_le_mul hE hq (pairNorm_nonneg _) (by positivity)

#print axioms block_as_raw
#print axioms rawResidual_succ
#print axioms rawBlock_approx
#print axioms block_approx_linear
end BaxterNLFT
end
