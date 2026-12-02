module
public import MomentLowerParams
public import MomentJumpTuple
public import MomentRootMeanRate

@[expose] public section
namespace WangMomentSharp
open Finset Filter Topology Real Polynomial
noncomputable section

theorem reflected_root_bound (n:ℕ)(S:Finset ℝ)(hcard:S.card=n)(hS:∀u∈S,0<u∧u<1)
    (K:ℝ)(hK:0<K)(hb:∀ x∈Set.Icc 0 1,|(jumpRootPoly S).eval x|≤K*(1/4:ℝ)^n)
    (r:ℝ)(hr:1<r) :
    ((r-1)^2/(4*r))*(2*(n:ℝ)/(r+1)-Real.log K)≤(n:ℝ)-∑u∈S,u^2:=by
  classical
  let e:S ≃ Fin n := Finset.equivFinOfCardEq hcard
  let z:Fin n→ℝ:=fun i=>1-(e.symm i).val^2
  let p:ℝ[X]:=∏i:Fin n,(X-C (z i))
  have h0(i:Fin n):0≤z i:=by
    have hh:=hS _ (e.symm i).property
    dsimp[z]
    nlinarith [mul_pos hh.1 (sub_pos.mpr hh.2)]
  have h1(i:Fin n):z i≤1:=by dsimp[z];nlinarith
  have heval(x:ℝ):|p.eval x|=|(jumpRootPoly S).eval (1-x)|:=by
    simp only [p,jumpRootPoly,eval_prod,eval_sub,eval_X,eval_C,Finset.abs_prod]
    rw [←Equiv.prod_comp e (fun i:Fin n=>|x-z i|)]
    simp only [z,Equiv.symm_apply_apply]
    calc
      _ = ∏u:S,|1-x-u.val^2| := by
        apply Finset.prod_congr rfl
        intro u hu
        rw [←abs_neg]
        congr 1
        ring
      _ = _ := Finset.prod_attach S (fun u=>|1-x-u^2|)
  have hdeg:p.natDegree≤n:=by
    dsimp[p]
    simp
  have hpb(x:ℝ)(hx:x∈Set.Icc 0 1):|p.eval x|≤K*(1/4:ℝ)^n:=by
    rw [heval]
    exact hb _ ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h:=root_mean_rate n z h0 h1 p rfl K hK hdeg hpb r hr
  have hs:∑i:Fin n,z i=(n:ℝ)-∑u∈S,u^2:=by
    have hh:=Equiv.sum_comp e z
    rw [←hh]
    simp [z,Finset.sum_sub_distrib,hcard]
    exact Finset.sum_attach S (fun u=>u^2)
  rwa [hs] at h

theorem lower_root_mean_uniform (K:ℕ→ℝ)
    (hK:Tendsto (fun n:ℕ=>Real.log (K n)/n) atTop (𝓝 0))(hKpos:∀ᶠ n:ℕ in atTop,0<K n)
    (ε:ℝ)(hε:0<ε):
    ∀ᶠ n:ℕ in atTop,∀S:Finset ℝ,S.card=n→(∀u∈S,0<u∧u<1)→
      (∀ x∈Set.Icc 0 1,|(jumpRootPoly S).eval x|≤K n*(1/4:ℝ)^n)→
      ∑u∈S,u^2≤(1/2+ε)*(n:ℝ):=by
  let r:ℝ:=1+4/ε
  have hr:1<r:=by dsimp[r];linarith [div_pos (by norm_num : (0:ℝ)<4) hε]
  have hr0:0<r:=by linarith
  let A:ℝ:=(r-1)^2/(4*r)
  have hA:0<A:=by dsimp[A];positivity
  have hcoef:(1/2:ℝ)-ε/2≤A*2/(r+1):=by
    have hgap:(1/2:ℝ)-A*2/(r+1)=(3*r-1)/(2*r*(r+1)):=by dsimp[A];field_simp;ring
    have hupper:(3*r-1)/(2*r*(r+1))≤3/(2*r):=by
      apply (div_le_div_iff₀ (by positivity : 0<2*r*(r+1)) (by positivity : 0<2*r)).2
      nlinarith
    have hsmall:3/(2*r)≤ε/2:=by
      apply (div_le_iff₀ (by positivity : 0<2*r)).2
      have he:ε*r=ε+4:=by dsimp[r];field_simp
      nlinarith
    linarith
  have hev : ∀ᶠ n:ℕ in atTop,Real.log (K n)/n < ε/(2*A) :=
    (tendsto_order.1 hK).2 _ (by positivity)
  filter_upwards [hev,hKpos,eventually_gt_atTop (0:ℕ)] with n hn2 hkp hn S hcard hS hb
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hn1:=reflected_root_bound n S hcard hS (K n) hkp hb r hr
  have h1: A*(2/(r+1)-Real.log (K n)/n)≤((n:ℝ)-∑u∈S,u^2)/n:=by
    apply (le_div_iff₀ hnR).2
    change A*(2*(n:ℝ)/(r+1)-Real.log (K n))≤(n:ℝ)-∑u∈S,u^2 at hn1
    convert hn1 using 1
    field_simp
  have h2:A*(Real.log (K n)/n)≤ε/2:=by
    have hmul:=mul_le_mul_of_nonneg_left hn2.le hA.le
    convert hmul using 1
    field_simp
  have hh:(1/2:ℝ)-ε≤((n:ℝ)-∑u∈S,u^2)/n:=by
    simp only [div_eq_mul_inv,mul_sub,mul_assoc] at hcoef h1 h2 ⊢
    linarith
  have hh':=(le_div_iff₀ hnR).1 hh
  linarith

#print axioms lower_root_mean_uniform
end
end WangMomentSharp
