module
public import MomentRootMeanRate

@[expose] public section
open Polynomial Real Finset Set MeasureTheory
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I]

noncomputable def rootPoly (n:ℕ)(y:Fin n→ℝ):ℝ[X] :=
  ∏ i : Fin n, (X-C (y i))

theorem rootPoly_spec (n:ℕ)(y:Fin n→ℝ) :
    (rootPoly n y).Monic ∧ (rootPoly n y).natDegree=n := by
  constructor
  · exact monic_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)
  · rw [rootPoly,natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)]
    simp

theorem rootPoly_eval (n:ℕ)(y:Fin n→ℝ)(x:ℝ):
    (rootPoly n y).eval x=∏ i:Fin n,(x-y i):=by
  rw [rootPoly,eval_prod]
  simp

theorem rootPoly_scale (n:ℕ)(y:Fin n→ℝ)(L:ℝ)(hL:0<L)(x:ℝ) :
    (rootPoly n y).eval (L*x)=L^n*(rootPoly n (fun i=>y i/L)).eval x:=by
  rw [rootPoly_eval,rootPoly_eval]
  have hc : (∏ i : Fin n, L)=L^n:=by simp
  rw [←hc,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  field_simp

theorem residual_norm_clear (n:ℕ)(hn:1≤n)(a N M:ℝ)(ha:0<a)(hM:0<M)
    (h:M/6*(a/(8*((2*n:ℕ):ℝ)^2))^3 ≤ N*2*(a^2/4)^n*(a^3/3)) :
    M ≤ (4*N*(32*(n:ℝ)^2)^3)*(a^2/4)^n := by
  have hD:0<32*(n:ℝ)^2:=by positivity
  have hD' : 0<8*((2*n:ℕ):ℝ)^2:=by positivity
  have he : 8*((2*n:ℕ):ℝ)^2=32*(n:ℝ)^2:=by push_cast;ring
  rw [he] at h
  let C : ℝ:=6*(32*(n:ℝ)^2)^3/a^3
  have hC:0<C:=by dsimp[C];positivity
  have hh:=mul_le_mul_of_nonneg_left h hC.le
  have hleft : C*(M/6*(a/(32*(n:ℝ)^2))^3)=M:=by
    dsimp[C];field_simp
  have hright : C*(N*2*(a^2/4)^n*(a^3/3))=(4*N*(32*(n:ℝ)^2)^3)*(a^2/4)^n:=by
    dsimp[C];field_simp;ring
  rwa [hleft,hright] at hh

/-- Full new analytic finite core, from the source optimizer sign and tail
conditions down to a lower bound on its normalized residual-square sum. -/
theorem finite_analytic_core (v:I→ℝ)(n:ℕ)(hn:1≤n)(a N:ℝ)
    (ha:0<a)(hN:0<N)(hv:∀i,|v i|≤a)
    (y:Fin n→ℝ)(hy0:∀i,0<y i)(hy1:∀i,y i≤a^2)
    (hm:∀ j,1≤j→j≤n→∑ i,(v i)^(2*j+1)=0)
    (hsign:∀ᵐ t ∂volume,0≤polyTail v (rootPoly n y) t)
    (htail:∀ᵐ t ∂(volume.restrict (Set.Icc 0 a)),1≤|signedTail v t| ∧ |signedTail v t|≤N)
    (r:ℝ)(hr:1<r) :
    ((r-1)^2/(4*r))*(2*(n:ℝ)/(r+1)-Real.log (4*N*(32*(n:ℝ)^2)^3))≤
      ∑ i:Fin n,y i/a^2 := by
  let p:=rootPoly n y
  let q:=rootPoly n (fun i=>y i/a^2)
  let K:=4*N*(32*(n:ℝ)^2)^3
  obtain ⟨hp,hd⟩:=rootPoly_spec n y
  obtain ⟨hq,hqd⟩:=rootPoly_spec n (fun i=>y i/a^2)
  have hc:Continuous (fun t:ℝ=>|p.eval (t^2)|):=(p.continuous.comp (continuous_id.pow _)).abs
  obtain ⟨t,ht,htmax⟩:=isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) a).Nonempty from ⟨0,by exact ⟨le_rfl,ha.le⟩⟩) hc.continuousOn
  let M:=|p.eval (t^2)|
  have hb (x:ℝ)(hx:x∈Set.Icc 0 a):|p.eval (x^2)|≤M:=htmax hx
  have hM:0<M:=by
    have h0 : p.eval (0:ℝ)≠0:=by
      change (rootPoly n y).eval 0 ≠ 0
      rw [rootPoly_eval]
      exact Finset.prod_ne_zero_iff.mpr fun i _=>by linarith [hy0 i]
    exact lt_of_lt_of_le (abs_pos.mpr h0) (by simpa using hb 0 ⟨le_rfl,ha.le⟩)
  have h:=residual_norm_bound v p n hn a N ha hN.le hv hp hd hm hsign htail M hM hb t ht rfl
  have hMbound:=residual_norm_clear n hn a N M ha hM h
  have hK:0<K:=by dsimp[K];positivity
  have hqbound (x:ℝ)(hx:x∈Set.Icc 0 1): |q.eval x|≤K*(1/4:ℝ)^n:=by
    let s:=a*Real.sqrt x
    have hs:s∈Set.Icc 0 a:=by
      refine ⟨by positivity,mul_le_of_le_one_right ha.le ?_⟩
      exact (Real.sqrt_le_one).2 hx.2
    have he:s^2=a^2*x:=by dsimp[s];rw [mul_pow,Real.sq_sqrt hx.1]
    have heval:p.eval (s^2)=(a^2)^n*q.eval x:=by rw [he];exact rootPoly_scale n y (a^2) (by positivity) x
    have hh:=hb s hs
    rw [heval,abs_mul,abs_of_pos (by positivity : 0<(a^2)^n)] at hh
    have hb' := hh.trans hMbound
    have hmul:K*(a^2/4)^n=(a^2)^n*(K*(1/4:ℝ)^n):=by
      rw [show a^2/4=a^2*(1/4) by ring,mul_pow];ring
    change (a^2)^n*|q.eval x|≤K*(a^2/4)^n at hb'
    rw [hmul] at hb'
    exact (mul_le_mul_iff_right₀ (by positivity : 0<(a^2)^n)).1 hb'
  exact root_mean_rate n (fun i=>y i/a^2) (fun i=>div_nonneg (hy0 i).le (sq_nonneg a))
    (fun i=>(div_le_one (by positivity : 0<a^2)).2 (hy1 i))
    q rfl K hK hqd.le hqbound r hr

#print axioms finite_analytic_core
end WangMomentSharp
