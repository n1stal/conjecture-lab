module
public import PureRows

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- Exact two-state weighted amplitude rows preserving the binary
harmonic and fourth potentials. This is the physical adaptive binary
measurement, constructed directly instead of assuming optimality. -/
theorem binary_amplitudes {r a b:ℝ}(hr:0<r)(hr1:r<1)(ha:0≤a)(hb:0≤b):
    ∃ X Y:Bool→ℝ,
      (∀y,0≤X y ∧ 0≤Y y) ∧
      (∑y:Bool,(X y)^2)=a ∧ (∑y:Bool,(Y y)^2)=b ∧
      (∑y:Bool,X y*Y y)=r*Real.sqrt a*Real.sqrt b ∧
      (∑y:Bool,harm ((X y)^2) ((Y y)^2))=r^2*harm a b ∧
      (∑y:Bool,fourth ((X y)^2) ((Y y)^2))=r^4*fourth a b := by
  let A:=a+b
  let u:=pairU a b
  let v:=r*u
  have hA:0≤A:=add_nonneg ha hb
  have hu:0≤u:=u_nonneg ha hb
  have hu1:u≤1/2:=u_le_half ha hb
  have hv:0≤v:=mul_nonneg hr.le hu
  have hv1:v<1/2:=by
    have hh:=mul_le_mul_of_nonneg_left hu1 hr.le
    dsimp [v]
    linarith
  have hrad:0<1-4*v^2:=by
    have h:= (sq_lt_sq₀ hv (by norm_num : 0≤(1/2:ℝ))).mpr hv1
    nlinarith only [h]
  let s:=Real.sqrt (1-4*v^2)
  let f:ℝ:=(1+s)/2
  let g:ℝ:=(1-s)/2
  have hs:0<s:=Real.sqrt_pos.mpr hrad
  have hs2:s^2=1-4*v^2:=Real.sq_sqrt hrad.le
  have hs1:s≤1:=(sq_le_sq₀ hs.le (by norm_num)).mp (by nlinarith [sq_nonneg v])
  have hf:0≤f:=by dsimp [f];linarith
  have hg:0≤g:=by dsimp [g];linarith
  have hfg:f+g=1:=by dsimp [f,g];ring
  have hfgdiff:f-g=s:=by dsimp [f,g];ring
  have hprod:f*g=v^2:=by dsimp [f,g];nlinarith [hs2]
  have hAu:A*u=Real.sqrt a*Real.sqrt b:=(sqrt_pair_eq_Au ha hb).symm
  have hAv:A*v=r*Real.sqrt a*Real.sqrt b:=by
    dsimp [v]
    calc
      A*(r*u)=r*(A*u):=by ring
      _=_:=by rw [hAu];ring
  have hAv2:(A*v)^2=r^2*a*b:=by
    rw [hAv,show r*Real.sqrt a*Real.sqrt b=r*(Real.sqrt a*Real.sqrt b) by ring,
      mul_pow,sqrt_pair_sq ha hb];ring
  have hr2:r^2≤1:=by simpa using (sq_le_sq₀ hr.le (by norm_num : (0:ℝ)≤1)).mpr hr1.le
  have hAb:(a-b)^2≤(A*s)^2:=by
    have hh:=mul_le_mul_of_nonneg_right hr2 (mul_nonneg ha hb)
    have he:(A*s)^2=A^2-4*(A*v)^2:=by rw [mul_pow,hs2,mul_pow];ring
    dsimp [A] at *
    nlinarith only [hh,he,hAv2]
  have hAbs:|a-b|≤A*s:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA hs.le)).mp
    (by rw [sq_abs];exact hAb)
  have h1:0≤a-A*g:=by
    have hh:-(A*s)≤a-b:=(abs_le.mp hAbs).1
    dsimp [A,g] at *
    nlinarith only [hh]
  have h2:a-A*g≤A*s:=by
    have hh:a-b≤A*s:=(abs_le.mp hAbs).2
    dsimp [A,g] at *
    nlinarith only [hh]
  let L:ℝ:=(a-A*g)/s
  let M:ℝ:=A-L
  have hL:0≤L:=div_nonneg h1 hs.le
  have hL1:L≤A:=by
    dsimp [L]
    apply (div_le_iff₀ hs).mpr
    exact h2
  have hM:0≤M:=sub_nonneg.mpr hL1
  have hLM:L+M=A:=by dsimp [M];ring
  have hLs:L*s=a-A*g:=by
    dsimp [L]
    field_simp [hs.ne'] <;> ring
  have ha':L*f+M*g=a:=by
    dsimp [M]
    have h':L*(f-g)=a-A*g:=by rw [hfgdiff,hLs]
    nlinarith only [h']
  have hb':L*g+M*f=b:=by
    have hsum:(L*f+M*g)+(L*g+M*f)=A:=by
      calc
        _=(L+M)*(f+g):=by ring
        _=A:=by rw [hLM,hfg,mul_one]
    dsimp [A] at hsum
    linarith
  let X(y:Bool):ℝ:=if y then Real.sqrt (M*g) else Real.sqrt (L*f)
  let Y(y:Bool):ℝ:=if y then Real.sqrt (M*f) else Real.sqrt (L*g)
  have hx(y:Bool):0≤X y:=by cases y <;> simp [X,Real.sqrt_nonneg]
  have hy(y:Bool):0≤Y y:=by cases y <;> simp [Y,Real.sqrt_nonneg]
  have hsX:(X false)^2=L*f ∧ (X true)^2=M*g:=by
    constructor
    · simpa [X] using Real.sq_sqrt (mul_nonneg hL hf)
    · simpa [X] using Real.sq_sqrt (mul_nonneg hM hg)
  have hsY:(Y false)^2=L*g ∧ (Y true)^2=M*f:=by
    constructor
    · simpa [Y] using Real.sq_sqrt (mul_nonneg hL hg)
    · simpa [Y] using Real.sq_sqrt (mul_nonneg hM hf)
  have hcross (z:ℝ)(hz:0≤z):
      Real.sqrt (z*f)*Real.sqrt (z*g)=z*v := by
    apply (sq_eq_sq₀ (by positivity) (mul_nonneg hz hv)).mp
    rw [sqrt_pair_sq (mul_nonneg hz hf) (mul_nonneg hz hg),mul_pow]
    calc
      z*f*(z*g)=z^2*(f*g):=by ring
      _=z^2*v^2:=by rw [hprod]
  have hharm (z:ℝ)(hz:0≤z):harm (z*f) (z*g)=z*v^2 := by
    by_cases hz0:z=0
    · simp [hz0,harm]
    · have hden:z*f+z*g=z:=by rw [←mul_add,hfg,mul_one]
      unfold harm
      rw [hden]
      apply (div_eq_iff hz0).mpr
      calc
        z*f*(z*g)=z^2*(f*g):=by ring
        _=z*v^2*z:=by rw [hprod];ring
  have hfour (z:ℝ)(hz:0≤z):fourth (z*f) (z*g)=z*v^4 := by
    by_cases hz0:z=0
    · simp [hz0,fourth]
    · have hden:z*f+z*g=z:=by rw [←mul_add,hfg,mul_one]
      unfold fourth
      rw [hden]
      apply (div_eq_iff (pow_ne_zero 3 hz0)).mpr
      calc
        (z*f*(z*g))^2=((z^2)*(f*g))^2:=by ring
        _=z*v^4*z^3:=by rw [hprod];ring
  refine ⟨X,Y,fun y=>⟨hx y,hy y⟩,?_,?_,?_,?_,?_⟩
  · simp only [Fintype.sum_bool,hsX.1,hsX.2]
    nlinarith only [ha']
  · simp only [Fintype.sum_bool,hsY.1,hsY.2]
    nlinarith only [hb']
  · simp [Fintype.sum_bool,X,Y]
    rw [hcross L hL,mul_comm (Real.sqrt (M*g)) (Real.sqrt (M*f)),hcross M hM,←add_mul,show M+L=A by linarith,hAv]
  · simp only [Fintype.sum_bool,hsX.1,hsX.2,hsY.1,hsY.2]
    rw [hharm L hL,harm_sym (M*g) (M*f),hharm M hM,←add_mul,show M+L=A by linarith,
      harm_eq_Au2 ha hb]
    dsimp [A,v,u]
    ring
  · simp only [Fintype.sum_bool,hsX.1,hsX.2,hsY.1,hsY.2]
    rw [hfour L hL,fourth_sym (M*g) (M*f),hfour M hM,←add_mul,show M+L=A by linarith,
      fourth_eq_Au4 ha hb]
    dsimp [A,v,u]
    ring

variable {m:ℕ}{p:Prior m}{i j:Fin m}{r:ℝ}

theorem binary_step (hr:0<r)(hr1:r<1)(hp:PositivePrior p)(hij:i≠j)
    (hs:TwoSupported p i j):
    ∃ M:WeightedStep (negativeGram m r) p,
      (∀y:Fin M.outcomes,TwoSupported (posterior M y) i j) ∧
      (∑y:Fin M.outcomes,C (posterior M y))=r^2*C p ∧
      (∑y:Fin M.outcomes,G (posterior M y))=r^4*G p := by
  obtain ⟨X,Y,hXY,hX,hY,hcross,hC,hG⟩:=binary_amplitudes hr hr1 (hp i) (hp j)
  let z(y:Bool)(k:Fin m):ℝ:=if k=i then X y else if k=j then -Y y else 0
  have hz(y:Bool):z y i=X y ∧ z y j= -Y y:=by simp [z,hij.symm]
  have hGram(a b:Fin m):((∑y:Bool,z y a*z y b:ℝ):ℂ)=
      weightedGram (negativeGram m r) p a b := by
    by_cases ha:a=i
    · subst a
      by_cases hb:b=i
      · subst b
        simp_rw [(hz _).1,←pow_two,hX]
        simp [weightedGram,negativeGram,Real.mul_self_sqrt (hp i)]
      · by_cases hb':b=j
        · subst b
          simp_rw [(hz _).1,(hz _).2,mul_neg,sum_neg_distrib,hcross]
          push_cast
          simp [weightedGram,negativeGram,hij,Complex.ofReal_mul]
          ring
        · simp [z,hb,hb',weightedGram,hs b hb hb']
    · by_cases ha':a=j
      · subst a
        by_cases hb:b=i
        · subst b
          simp_rw [(hz _).2,(hz _).1,neg_mul,mul_comm (Y _) (X _),sum_neg_distrib,hcross]
          push_cast
          simp [weightedGram,negativeGram,hij.symm,Complex.ofReal_mul]
          ring
        · by_cases hb':b=j
          · subst b
            simp_rw [(hz _).2,neg_mul_neg,←pow_two,hY]
            simp [weightedGram,negativeGram,Real.mul_self_sqrt (hp j)]
          · simp [z,hb,hb',weightedGram,hs b hb hb']
      · simp [z,ha,ha',weightedGram,hs a ha ha']
  let M:=realRows (Γ:=negativeGram m r) (p:=p) z hGram
  have hS(y:Bool):TwoSupported (fun k=>(z y k)^2) i j:=by
    intro k hk hkj
    simp [z,hk,hkj]
  refine ⟨M,?_,?_,?_⟩
  · intro y k hk hkj
    let e:=Fintype.equivFin Bool
    have he:=realRows_posterior z hGram (e.symm y) k
    change posterior M y k=0
    rw [show y=e (e.symm y) from (Equiv.apply_symm_apply e y).symm,he]
    exact hS (e.symm y) k hk hkj
  · unfold M
    rw [realRows_sum,C_two hij hs]
    have hh(y:Bool):C (fun k=>(z y k)^2)=harm ((X y)^2) ((Y y)^2):=by
      rw [C_two hij (hS y),(hz y).1,(hz y).2,neg_sq]
    simp_rw [hh]
    exact hC
  · unfold M
    rw [realRows_sum,G_two hij hs]
    have hh(y:Bool):G (fun k=>(z y k)^2)=fourth ((X y)^2) ((Y y)^2):=by
      rw [G_two hij (hS y),(hz y).1,(hz y).2,neg_sq]
    simp_rw [hh]
    exact hG

/-- Arbitrarily many fresh-copy binary-optimal steps, supported on
the same two possible physical signal states, with exact potential
values on the actual tree. -/
theorem binary_plan (N:ℕ)(hr:0<r)(hr1:r<1)(hp:PositivePrior p)
    (hij:i≠j)(hs:TwoSupported p i j):
    ∃ P:Plan (negativeGram m r) N p,total C P=r^(2*N)*C p ∧ total G P=r^(4*N)*G p := by
  induction N generalizing p with
  | zero=>exact ⟨.done p,by simp [total],by simp [total]⟩
  | succ N ih=>
    obtain ⟨M,hM,hMC,hMG⟩:=binary_step hr hr1 hp hij hs
    choose Q hQ using fun y:Fin M.outcomes=>ih (posterior_nonneg M y) (hM y)
    refine ⟨.branch M Q,?_,?_⟩
    · simp only [total]
      simp_rw [(hQ _).1]
      rw [←mul_sum,hMC,show 2*(N+1)=2*N+2 by omega,pow_add]
      ring
    · simp only [total]
      simp_rw [(hQ _).2]
      rw [←mul_sum,hMG,show 4*(N+1)=4*N+4 by omega,pow_add]
      ring

#print axioms binary_amplitudes
#print axioms binary_step
#print axioms binary_plan
end PurePrefactor
end

