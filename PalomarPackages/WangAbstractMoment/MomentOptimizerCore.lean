module
public import MomentResidualSplit

@[expose] public section
open Polynomial Finset MeasureTheory Filter Topology
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I] [DecidableEq I]

noncomputable def normalizedMass (τ:I)(x:I→ℝ):ℝ:=momentSquareSum x/(x τ)^2

/-- Explicit finite lower bound on the normalized mass of actual positive
optimizers in the nontrivial branch W<2k and a≤2. -/
theorem optimizer_finite_mass {k:ℕ}{τ:I}{x:I→ℝ}
    (hk:1≤k)(hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x)
    (ha2:x τ≤2)(hW:normalizedMass τ x<2*(k:ℝ))
    (r:ℝ)(hr:1<r):
    1+2*((r-1)^2/(4*r))*(2*(k:ℝ)/(r+1)-Real.log ((4*369*32^3:ℝ)*(k:ℝ)^8))≤
      normalizedMass τ x:=by
  obtain ⟨h,H⟩:=optimizer_conditions hx hc
  obtain ⟨R⟩:=optimizer_residual_exists hk hx hc H
  let a:=x τ
  let Q:=momentSquareSum x
  let W:=normalizedMass τ x
  let y:Fin k→ℝ:=fun i=>R.y i
  let m:Fin k→ℝ:=fun i=>multiplicity x R.y i
  let e:Fin k:=⟨k-1,by omega⟩
  let N:ℝ:=369*(k:ℝ)^2
  have ha:1<a:=H.stationarity.top
  have hQ:0<Q:=feasible_square_pos hx.1
  have ha0:0<a:=by linarith
  have hW':W=Q/a^2:=rfl
  have hQ8:Q≤8*(k:ℝ):=by
    have h1:(0:ℝ)≤k:=by positivity
    have hwa:Q≤2*(k:ℝ)*a^2:=by
      change Q/a^2<2*(k:ℝ) at hW
      exact ((div_lt_iff₀ (sq_pos_of_pos ha0)).1 hW).le
    have h2:a^2≤4:=by nlinarith [ha2,ha]
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤2*(k:ℝ) by positivity)]
  obtain ⟨hm2,he,hy1,hrest⟩:=residual_multiplicity_min hk hx.1 ha R
  have hQeq:Q=a^2+∑i,m i*y i:=residual_mass x τ k R ha0
  have hmass:=multiplicity_bound y m a Q e (residual_injective x τ k R)
    he (fun i=>(R.hy0 i i.isLt).le) (fun i=>hy1 i i.isLt)
    (fun i=>by dsimp[m];positivity) ha.le ha2 hQeq
    (actual_residual_weighted_split hk hx hc H R)
  have hcount:(nonzeroCount x:ℝ)=1+∑i,m i:=residual_count x τ k R ha0
  have hN: (nonzeroCount x:ℝ)≤N:=by
    have hkR:1≤(k:ℝ):=by exact_mod_cast hk
    simp only [Fintype.card_fin] at hmass
    have hMul:=mul_le_mul_of_nonneg_left hQ8 (show 0≤46*(k:ℝ) by positivity)
    rw [hcount]
    dsimp[N]
    nlinarith [sq_nonneg ((k:ℝ)-1)]
  let P:=actualTailProfile x τ a R.y k rfl ha0 R.hy0 R.hytop R.hcls R.hs
  have hm:=feasible_odd_moments hx.1
  have hs:=profile_sign_aligned x k P hk hm
  have hlo:=profile_tail_abs_lower x k P hk hm
  have htail:∀ᵐ t ∂(volume.restrict (Set.Icc 0 a)),1 ≤ |signedTail x t| ∧ |signedTail x t| ≤N:=by
    filter_upwards [hlo] with t ht
    exact ⟨ht,(signedTail_abs_le_count x t).trans hN⟩
  have hN0:0<N:=by dsimp[N];positivity
  have hroot:=finite_analytic_core x k hk a N ha0 hN0 P.hv y
      (fun i=>R.hy0 i i.isLt) (fun i=>(R.hytop i i.isLt).le)
      hm hs htail r hr
  have hK:4*N*(32*(k:ℝ)^2)^3=(4*369*32^3:ℝ)*(k:ℝ)^8:=by dsimp[N];ring
  rw [hK] at hroot
  have hrootW:1+2*∑i,y i/a^2≤W:=by
    rw [hW',hQeq,add_div,div_self (sq_pos_of_pos ha0).ne',Finset.sum_div]
    apply add_le_add_right
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hm':(2:ℝ)≤m i:=by change (2:ℝ)≤(multiplicity x R.y i:ℝ);exact_mod_cast hm2 i i.isLt
    have hy0:0≤y i/a^2:=div_nonneg (R.hy0 i i.isLt).le (sq_nonneg a)
    convert mul_le_mul_of_nonneg_right hm' hy0 using 1
    ring
  change 1+2*((r-1)^2/(4*r))*(2*(k:ℝ)/(r+1)-Real.log ((4*369*32^3:ℝ)*(k:ℝ)^8))≤W
  linarith only [hroot,hrootW]

#print axioms optimizer_finite_mass
end WangMomentSharp
