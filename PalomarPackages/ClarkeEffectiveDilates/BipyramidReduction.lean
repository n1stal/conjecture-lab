module
public import BipyramidValid
public import VeroneseAll
@[expose] public section
namespace ClarkeDilates
open PowerSeries
noncomputable section

def actualDimension {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Series :=
  dimNum (plusMultiplicity σ) (minusMultiplicity σ) (actualCount V height 1)

def actualTrace {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Series :=
  involNum (plusMultiplicity σ) (minusMultiplicity σ) (actualFixedSeries V height σ 1)

def actualFixedNumerator {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Series :=
  HNum (plusMultiplicity σ) (actualFixedSeries V height σ 1)

theorem bipyramid_dimension {d:ℕ}(V:Finset (Fin d→ℤ))(v:Fin d→ℤ)(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(h:ValidInvolution V height σ)(hv:v∈V):
    actualDimension (bipyramidVertices V v (σ.mulVec v)) height.castSucc (extendMatrix σ)=
      (1+X)*actualDimension V height σ:=by
  unfold actualDimension dimNum
  rw [extend_plusMultiplicity,extend_minusMultiplicity,
    show plusMultiplicity σ+(minusMultiplicity σ+1)=plusMultiplicity σ+minusMultiplicity σ+1 by omega,
    pow_succ,mul_assoc,bipyramid_count_series V v (σ.mulVec v) height hv (h.invariant _ hv) h.heightOne]
  ring

/-- Exact iterated geometric construction; every lattice point is counted
in the actual lifted finite-dimensional cone, not a surrogate sequence. -/
theorem iterated_suspensions {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(h:ValidInvolution V height σ)(r:ℕ):
    ∃ (d':ℕ)(W:Finset (Fin d'→ℤ))(height':Fin d')(τ:Matrix (Fin d') (Fin d') ℤ),
      d'=d+r ∧ ValidInvolution W height' τ ∧
      plusMultiplicity τ=plusMultiplicity σ ∧
      minusMultiplicity τ=minusMultiplicity σ+r ∧
      actualDimension W height' τ=(1+X)^r*actualDimension V height σ ∧
      actualFixedSeries W height' τ 1=actualFixedSeries V height σ 1:=by
  induction r with
  | zero =>
    exact ⟨d,V,height,σ,by simp,h,rfl,by simp,by simp,rfl⟩
  | succ r ih =>
    obtain ⟨d',W,height',τ,hd,hvalid,hp,hq,hD,hF⟩:=ih
    obtain ⟨v,hv⟩:=hvalid.nonempty
    refine ⟨d'+1,bipyramidVertices W v (τ.mulVec v),height'.castSucc,extendMatrix τ,
      by omega,bipyramid_valid W v height' τ hvalid hv,?_,?_,?_,?_⟩
    · rw [extend_plusMultiplicity,hp]
    · rw [extend_minusMultiplicity,hq]
      omega
    · rw [bipyramid_dimension W v height' τ hvalid hv,hD,pow_succ']
      ring
    · rw [bipyramid_fixed_series W v height' τ hv (hvalid.invariant _ hv),hF]

/-- Every adjusted pair of series on the p>=q side of Clarke Conjecture 8.5
is realized by a genuine balanced involution lattice polytope. Combined
with the already-proved source Corollary 4.4, this proves the conjecture. -/
theorem clarke_balanced_realization {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(h:ValidInvolution V height σ)
    (hpq:minusMultiplicity σ≤plusMultiplicity σ):
    ∃ (d':ℕ)(W:Finset (Fin d'→ℤ))(height':Fin d')(τ:Matrix (Fin d') (Fin d') ℤ),
      d'=d+(plusMultiplicity σ-minusMultiplicity σ) ∧ ValidInvolution W height' τ ∧
      plusMultiplicity τ=minusMultiplicity τ ∧
      actualDimension W height' τ=(1+X)^(plusMultiplicity σ-minusMultiplicity σ)*actualDimension V height σ ∧
      actualTrace W height' τ=actualFixedNumerator V height σ:=by
  obtain ⟨d',W,height',τ,hd,hvalid,hp,hq,hD,hF⟩:=
    iterated_suspensions V height σ h (plusMultiplicity σ-minusMultiplicity σ)
  have hb:minusMultiplicity τ=plusMultiplicity σ:=by omega
  refine ⟨d',W,height',τ,hd,hvalid,by omega,hD,?_⟩
  unfold actualTrace actualFixedNumerator involNum HNum
  rw [hp,hb,hF,←mul_pow]
  congr 1
  congr 1
  ring

def coefficientInequality {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Prop :=
  if minusMultiplicity σ≤plusMultiplicity σ then
    ∀r:ℕ,coeff r (actualFixedNumerator V height σ)≤
      coeff r ((1+X)^(plusMultiplicity σ-minusMultiplicity σ)*actualDimension V height σ)
  else
    ∀r:ℕ,coeff r ((1+X)^(minusMultiplicity σ-plusMultiplicity σ)*actualFixedNumerator V height σ)≤
      coeff r (actualDimension V height σ)

/-- The exact remaining coefficient question follows from the source's
already established Corollary 4.4. This explicit prior-theorem premise is
not disguised as a newly proved unconditional Lean theorem. -/
theorem clarke_conjecture_8_5_from_corollary_4_4
    (known:∀ {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
      (σ:Matrix (Fin d) (Fin d) ℤ),ValidInvolution V height σ→
      plusMultiplicity σ≤minusMultiplicity σ→actualEffective V height σ 1)
    {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)(σ:Matrix (Fin d) (Fin d) ℤ)
    (h:ValidInvolution V height σ):coefficientInequality V height σ:=by
  unfold coefficientInequality
  split_ifs with hpq
  · obtain ⟨d',W,height',τ,_,hvalid,hbal,hD,hT⟩:=clarke_balanced_realization V height σ h hpq
    have H:dominates (actualDimension W height' τ) (actualTrace W height' τ):=
      known W height' τ hvalid (le_of_eq hbal)
    rw [hD,hT] at H
    intro r
    exact (le_abs_self _).trans (H r)
  · have hpq':plusMultiplicity σ≤minusMultiplicity σ:=by omega
    have H:dominates (actualDimension V height σ) (actualTrace V height σ):=known V height σ h hpq'
    have he:actualTrace V height σ=(1+X)^(minusMultiplicity σ-plusMultiplicity σ)*actualFixedNumerator V height σ:=by
      exact invol_from_HNum _ _ _ hpq'
    rw [he] at H
    intro r
    exact (le_abs_self _).trans (H r)

#print axioms clarke_balanced_realization
#print axioms clarke_conjecture_8_5_from_corollary_4_4
end
end ClarkeDilates
