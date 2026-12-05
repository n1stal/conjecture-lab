module
public import TailScaleUpper
public import TailScaleCutoff
public import TailEnvelope
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset MeasureTheory
open scoped Classical ENNReal Topology BigOperators Polynomial

/-- A single positive h simultaneously meets the marginal-height,
localization and finest-mesh constraints. No row variable occurs here. -/
private theorem exists_local_height {Δ Q η:ℝ}(hΔ:0<Δ)(hΔ1:Δ≤1)(hQ:0<Q)(hη:0<η) :
    ∃ h:ℝ,0<h ∧ h<η/2 ∧ Q*h≤1/2 ∧ Q*h≤η ∧ (1+Q*h/η)^2≤1+Δ := by
  let h:=min (η/4) (min (1/(4*Q)) (Δ*η/(4*Q)))
  have hh:0<h:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hh1:h≤η/4:=min_le_left _ _
  have hh2:h≤1/(4*Q):=(min_le_right _ _).trans (min_le_left _ _)
  have hh3:h≤Δ*η/(4*Q):=(min_le_right _ _).trans (min_le_right _ _)
  have H2:Q*h≤1/4 := by
    calc
      _ ≤ Q*(1/(4*Q)) := mul_le_mul_of_nonneg_left hh2 hQ.le
      _ = _ := by field_simp [hQ.ne'] <;> ring
  have H3:Q*h≤Δ*η/4 := by
    calc
      _ ≤ Q*(Δ*η/(4*Q)) := mul_le_mul_of_nonneg_left hh3 hQ.le
      _ = _ := by field_simp [hQ.ne'] <;> ring
  have hsmall:Q*h≤η := by
    have hm:=mul_le_mul_of_nonneg_right hΔ1 hη.le
    linarith
  let u:=Q*h/η
  have hu0:0≤u:=by dsimp [u]; positivity
  have huΔ:u≤Δ/4:=by
    dsimp [u]
    apply (div_le_iff₀ hη).2
    linarith [H3]
  have hu1:u≤1:=by linarith
  have hsq:u*u≤u:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu1 hu0
  refine ⟨h,hh,by linarith,by linarith,hsmall,?_⟩
  change (1+u)^2≤1+Δ
  nlinarith only [hsq,huΔ]

private theorem terminal_mesh_bounds {t D:ℝ}(ht:2≤t)(hD:0<D) :
    let Δ:ℝ:=(t^2)⁻¹
    let J:=Nat.ceil ((t+D)/Δ)
    let L:=scaleL Δ J
    0<Δ ∧ Δ≤1 ∧ 2≤L ∧ t≤L ∧ L≤t+D+1 := by
  dsimp only
  let Δ:ℝ:=(t^2)⁻¹
  let J:=Nat.ceil ((t+D)/Δ)
  let L:=scaleL Δ J
  have ht0:0<t:=by linarith
  have hΔ:0<Δ:=by dsimp [Δ]; positivity
  have hΔ1:Δ≤1:=by
    dsimp [Δ]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by positivity : 0<t^2)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0≤t+2 by linarith)]
  have hfrac:0<(t+D)/Δ:=div_pos (by linarith) hΔ
  have hceil:(t+D)/Δ≤(J:ℝ):=Nat.le_ceil _
  have hceil':(J:ℝ)<(t+D)/Δ+1:=Nat.ceil_lt_add_one hfrac.le
  have hlo:t+D≤L:=by
    change t+D≤(J:ℝ)*Δ
    exact (div_le_iff₀ hΔ).mp hceil
  have hhi:L≤t+D+1:=by
    have h:=mul_lt_mul_of_pos_right hceil' hΔ
    have he:((t+D)/Δ+1)*Δ=t+D+Δ:=by field_simp [hΔ.ne'] <;> ring
    rw [he] at h
    change L<t+D+Δ at h
    linarith
  exact ⟨hΔ,hΔ1,by linarith,by linarith,hhi⟩

/-- The sharp lower bound holds for ALL distinct rows once n is sufficiently
large depending only on A. Tail and height parameters are chosen before
applying the uniform finite-row rational Cauchy marginal theorem. -/
theorem rowTail_eventual_lower :
    ∃ c A₀:ℝ,0<c ∧ 0<A₀ ∧ ∀ A≥A₀,
      ∀ᶠ n:ℕ in atTop,∀ R:Row n,
        c*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A)≤rowTail R A := by
  obtain ⟨D,c,t₀,hD,hc,ht₀,hlower⟩:=scaleSlack_eventual_lower
  obtain ⟨C,hC,hupper⟩:=scaleSlack_uniform_upper
  let T:=max 2 t₀
  let A₀:=2*T/Real.pi
  let c₀:=c/(2*C)*Real.exp (-(D+1))/Real.sqrt (Real.pi/2)
  have hT:0<T:=(by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
  have hA₀:0<A₀:=by dsimp [A₀]; positivity
  have hc₀:0<c₀:=by dsimp [c₀]; positivity
  refine ⟨c₀,A₀,hc₀,hA₀,?_⟩
  intro A hA
  let t:=Real.pi*A/2
  have hApos:0<A:=hA₀.trans_le hA
  have htT:T≤t:=by
    have h:=mul_le_mul_of_nonneg_right hA Real.pi_pos.le
    have hAeq:A₀*Real.pi=2*T:=by dsimp [A₀]; field_simp [Real.pi_ne_zero]
    rw [hAeq] at h
    dsimp [t]
    linarith
  have ht2:2≤t:=(le_max_left _ _).trans htT
  have ht0:t₀≤t:=(le_max_right _ _).trans htT
  have ht:0<t:=by linarith
  have hsqrt:0<Real.sqrt t:=Real.sqrt_pos.2 ht
  let Δ:ℝ:=(t^2)⁻¹
  let J:=Nat.ceil ((t+D)/Δ)
  let L:=scaleL Δ J
  have hpar:=terminal_mesh_bounds ht2 hD
  change 0<Δ ∧ Δ≤1 ∧ 2≤L ∧ t≤L ∧ L≤t+D+1 at hpar
  obtain ⟨hΔ,hΔ1,hL2,htL,hLhi⟩:=hpar
  have hL:0<L:=by linarith
  have hLp:0<1+L:=by linarith
  let τ:=c/(2*C*(t*Real.sqrt t)*(1+L))
  have hτ:0<τ:=by dsimp [τ]; positivity
  obtain ⟨Q,hQ,hTail⟩:=poissonKernel_uniform_tail hτ
  obtain ⟨h,hh,hhη,hsmall,hη,hnear⟩:=exists_local_height hΔ hΔ1 hQ (scaleEta_pos Δ J)
  have hlow := hlower t ht0 h hh hhη
  change ∃ N:ℕ,∀ n≥N,∀ R:Row n,c/(t*Real.sqrt t)≤scaleSlack R t (1+Δ) h Δ J at hlow
  obtain ⟨N,hN⟩:=hlow
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn R
  have hn0:0<n:=by omega
  have hlow':c/(t*Real.sqrt t)≤scaleSlack R t (1+Δ) h Δ J:=
    hN n ((le_max_left _ _).trans hn) R
  let e:=rowTail R A
  have hup:scaleSlack R t (1+Δ) h Δ J≤C*(e*Real.exp L/L+τ*(1+L)):=
    hupper R hn0 hApos (by positivity) hh hΔ hΔ1 hQ.le hτ.le J hL2 hsmall hη hnear (hTail h hh)
  have hτeq : C*(τ*(1+L))=c/(2*(t*Real.sqrt t)) := by
    dsimp only [τ]
    field_simp [hC.ne',ht.ne',hsqrt.ne',hLp.ne'] <;> ring
  have hdouble : c/(t*Real.sqrt t)=2*(c/(2*(t*Real.sqrt t))) := by ring
  have hbalance:=hlow'.trans hup
  rw [mul_add,hτeq,hdouble] at hbalance
  have hhalf : c/(2*(t*Real.sqrt t))≤C*(e*Real.exp L/L) := by linarith only [hbalance]
  have hlowerX : c/(2*C*(t*Real.sqrt t))≤e*Real.exp L/L := by
    rw [show c/(2*C*(t*Real.sqrt t))=(c/(2*(t*Real.sqrt t)))/C by ring]
    exact (div_le_iff₀ hC).2 (by simpa only [mul_comm C (e*Real.exp L/L)] using hhalf)
  have hLmul : c/(2*C*(t*Real.sqrt t))*L≤e*Real.exp L := (le_div_iff₀ hL).1 hlowerX
  have hEL:=Real.exp_pos L
  have hlowE:(c/(2*C))*(Real.sqrt t)⁻¹*Real.exp (-L)≤e:=by
    calc
      _ = (c/(2*C*(t*Real.sqrt t))*t)/Real.exp L := by
        rw [Real.exp_neg]
        field_simp [hC.ne',ht.ne',hsqrt.ne',hEL.ne'] <;> ring
      _ ≤ (c/(2*C*(t*Real.sqrt t))*L)/Real.exp L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htL (by positivity)) hEL.le
      _ ≤ e := (div_le_iff₀ hEL).2 hLmul
  have hsqrtEq:Real.sqrt t=Real.sqrt (Real.pi/2)*Real.sqrt A:=by
    rw [show t=(Real.pi/2)*A by dsimp [t]; ring,Real.sqrt_mul (by positivity)]
  have hcoef : c₀*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A)=
      (c/(2*C))*(Real.sqrt t)⁻¹*Real.exp (-(t+D+1)) := by
    rw [hsqrtEq,show -(t+D+1)= -(D+1)+(-t) by ring,Real.exp_add,
      show -(Real.pi/2)*A= -t by dsimp [t]; ring]
    dsimp [c₀]
    field_simp [hC.ne',(Real.sqrt_pos.2 hApos).ne',
      (Real.sqrt_pos.2 (by positivity : 0<Real.pi/2)).ne'] <;> ring
  rw [hcoef]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -(t+D+1)≤ -L))
    (by positivity : 0≤(c/(2*C))*(Real.sqrt t)⁻¹)).trans hlowE

/-- Literal lower envelope bound, rather than an n-dependent collection of
polynomial witnesses. The supremum of eventual universal constants is
controlled at the exact square-root/exponential order. -/
theorem E_sharp_lower : ∃ c A₀:ℝ,0<c ∧ 0<A₀ ∧ ∀ A≥A₀,
    c*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A)≤E A := by
  obtain ⟨c,A₀,hc,hA0,h⟩:=rowTail_eventual_lower
  exact ⟨c,A₀,hc,hA0,fun A hA=>le_E_of_eventually_le (h A hA)⟩

/-- One actual polynomial per row at any fixed smaller constant below
the sharp lower tail scale. -/
theorem actual_polynomial_eventual_lower :
    ∃ c A₀:ℝ,0<c ∧ 0<A₀ ∧ ∀ A≥A₀,
      ∀ᶠ n:ℕ in atTop,∀ R:Row n,∃ p:ℝ[X],admissibleTail R p ∧
        c*(Real.sqrt A)⁻¹*Real.exp (-(Real.pi/2)*A)<tailMeasure A p := by
  obtain ⟨c,A₀,hc,hA0,h⟩:=rowTail_eventual_lower
  refine ⟨c/2,A₀,by positivity,hA0,?_⟩
  intro A hA
  apply exists_actual_polynomial_of_lt_eventual_row
  filter_upwards [h A hA] with n hn R
  have hApos:0<A:=hA0.trans_le hA
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith : c/2<c)
    (by positivity : 0<(Real.sqrt A)⁻¹)) (Real.exp_pos _)).trans_le (hn R)

#print axioms rowTail_eventual_lower
#print axioms E_sharp_lower
#print axioms actual_polynomial_eventual_lower
end Erdos1968Tail
