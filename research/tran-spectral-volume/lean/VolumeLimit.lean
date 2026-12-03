module
public import VolumeGood
public import VolumeRatios
@[expose] public section
open Filter Finset
open scoped BigOperators Topology
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3200000

theorem eventual_volume_error {m:ℕ}(hm:2≤ m){ε:ℝ}(hε:0<ε):
    ∃N:ℕ,∀n≥ N,
      1-ε<volAS m n/outerVolume m n ∧
      volAS m n/outerVolume m n≤ volAPPT m n/outerVolume m n ∧
      volAPPT m n/outerVolume m n≤1:=by
  let C:ℝ:=((m*m-1:ℕ):ℝ)
  let K:=shellK m
  let c:=4*C/ε+1
  have C0:0≤ C:=by positivity
  have K0:0≤ K:=by unfold K shellK;positivity
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have cp:0<c:=by dsimp [c];positivity
  have E1:C/(1+c/2)<ε/2:=by
    apply (div_lt_iff₀ (by positivity:0<1+c/2)).2
    have e:ε/2*(1+c/2)=C+3*ε/4:=by dsimp [c];field_simp [hε.ne'];ring
    rw [e];linarith
  let A:=c+2*C*c+4*(m:ℝ)^3*((m:ℝ)+1)*c+K*c^2+2*K*c^2/ε+(m:ℝ)+2
  obtain ⟨N,hN⟩:=exists_nat_gt A
  refine ⟨N,fun n hn=>?_⟩
  have Aterms1:0≤2*C*c:=by positivity
  have Aterms2:0≤4*(m:ℝ)^3*((m:ℝ)+1)*c:=by positivity
  have Aterms3:0≤ K*c^2:=by positivity
  have Aterms4:0≤2*K*c^2/ε:=by positivity
  have mn:m≤ n:=by
    have hmn:(m:ℝ)≤(n:ℝ):=by
      have nn:(N:ℝ)≤ n:=by exact_mod_cast hn
      dsimp [A] at hN
      linarith only [hN,nn,cp,Aterms1,Aterms2,Aterms3,Aterms4]
    exact_mod_cast hmn
  let D:=physDim m n
  have dp:0<(D:ℝ):=by exact_mod_cast physDim_pos hm mn
  have d4:4≤ D:=physDim_ge_four hm mn
  have d4r:(4:ℝ)≤ D:=by exact_mod_cast d4
  have nd:(n:ℝ)≤(D:ℝ):=by
    have h:n≤ D:=by dsimp [D];rw [dim_eq];exact Nat.le_mul_of_pos_left n (by omega)
    exact_mod_cast h
  have nr:(N:ℝ)≤ n:=by exact_mod_cast hn
  have dA:A<(D:ℝ):=hN.trans_le (nr.trans nd)
  have hcD:c<(D:ℝ):=by
    dsimp [A] at dA
    linarith only [dA,Aterms1,Aterms2,Aterms3,Aterms4,mp]
  have hsmall:C*(c/(D:ℝ))≤1/2:=by
    have e:2*C*c<(D:ℝ):=by
      dsimp [A] at dA
      linarith only [dA,cp,Aterms2,Aterms3,Aterms4,mp]
    rw [←mul_div_assoc]
    exact (div_le_iff₀ dp).2 (by linarith)
  have hlarge:4*(m:ℝ)^3*((m:ℝ)+1)*c<(D:ℝ):=by
    dsimp [A] at dA
    linarith only [dA,cp,Aterms1,Aterms3,Aterms4,mp]
  have t1:K*c^2/(D:ℝ)^2<1:=by
    have e:K*c^2<(D:ℝ):=by
      dsimp [A] at dA
      linarith only [dA,cp,Aterms1,Aterms2,Aterms4,mp]
    have d2:(D:ℝ)≤(D:ℝ)^2:=by nlinarith
    exact (div_lt_one (by positivity:0<(D:ℝ)^2)).2 (e.trans_le d2)
  have E2:K*c^2/(D:ℝ)<ε/2:=by
    have e:2*K*c^2/ε<(D:ℝ):=by
      dsimp [A] at dA
      linarith only [dA,cp,Aterms1,Aterms2,Aterms3,mp]
    have p:2*K*c^2<(D:ℝ)*ε:=(div_lt_iff₀ hε).1 e
    exact (div_lt_iff₀ dp).2 (by linarith only [p])
  have z:=spectral_volume_sandwich hm mn cp hsmall hlarge hcD t1
  change 1-(C/(1+c/2)+K*c^2/(D:ℝ))≤ volAS m n/outerVolume m n ∧
    volAS m n/outerVolume m n≤ volAPPT m n/outerVolume m n ∧
    volAPPT m n/outerVolume m n≤1 at z
  exact ⟨by linarith only [E1,E2,z.1],z.2.1,z.2.2⟩

theorem both_over_outer_tendsto{m:ℕ}(hm:2≤ m):
    Tendsto (fun n:ℕ=>volAS m n/outerVolume m n) atTop (𝓝 (1:ℝ)) ∧
    Tendsto (fun n:ℕ=>volAPPT m n/outerVolume m n) atTop (𝓝 (1:ℝ)):=by
  constructor <;> apply Metric.tendsto_atTop.mpr
  · intro ε hε
    obtain ⟨N,hN⟩:=eventual_volume_error hm hε
    refine ⟨N,fun n hn=>?_⟩
    obtain ⟨l,a,u⟩:=hN n hn
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (a.trans u))]
    linarith
  · intro ε hε
    obtain ⟨N,hN⟩:=eventual_volume_error hm hε
    refine ⟨N,fun n hn=>?_⟩
    obtain ⟨l,a,u⟩:=hN n hn
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr u)]
    linarith

/-- Tran's open asymptotic spectral-volume question: exact limits for both
actual absolute-separability and actual absolute-PPT spectra relative to CAS.
The state sets are defined by every global unitary on the physical tensor product. -/
theorem exact_AS_APPT_CAS_volume_limits{m:ℕ}(hm:2≤ m):
    Tendsto (fun n:ℕ=>volAS m n/volCAS m n) atTop (𝓝 (limitConstant m)) ∧
    Tendsto (fun n:ℕ=>volAPPT m n/volCAS m n) atTop (𝓝 (limitConstant m)) ∧
    Tendsto (fun n:ℕ=>volAS m n/volAPPT m n) atTop (𝓝 (1:ℝ)):=by
  obtain ⟨a,b⟩:=both_over_outer_tendsto hm
  have c:=outer_ratio_tendsto hm
  have x:=a.mul c
  have y:=b.mul c
  rw [one_mul] at x y
  refine ⟨x.congr' ?_,y.congr' ?_,?_⟩
  · filter_upwards [eventually_ge_atTop m] with n hn
    have Z:=outerVolume_pos hm hn
    have V:=volCAS_pos hm hn
    field_simp
  · filter_upwards [eventually_ge_atTop m] with n hn
    have Z:=outerVolume_pos hm hn
    have V:=volCAS_pos hm hn
    field_simp
  · have z:=a.div b (by norm_num:(1:ℝ)≠0)
    rw [one_div_one] at z
    refine z.congr' ?_
    have bp:∀ᶠ n in atTop,0<volAPPT m n/outerVolume m n:=b.eventually (lt_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop m,bp] with n hn hpos
    have Z:=outerVolume_pos hm hn
    have V:0<volAPPT m n:=(div_pos_iff_of_pos_right Z).1 hpos
    change (volAS m n/outerVolume m n)/(volAPPT m n/outerVolume m n)=volAS m n/volAPPT m n
    field_simp

#print axioms eventual_volume_error
#print axioms exact_AS_APPT_CAS_volume_limits
end
end AbsoluteVolume
