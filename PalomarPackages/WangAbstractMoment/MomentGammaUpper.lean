module
public import MomentGammaModel

@[expose] public section
namespace WangMomentSharp
open Finset
noncomputable section

theorem source_upper_via_optimizers (k:ℕ)(hk:0<k)(B:ℝ)(hB:0≤B)
    (hOpt:∀ (N:ℕ)(τ:Fin N)(y:Fin N→ℝ),MomentOptimizer k τ y→momentObjective τ y≤B):
    momentGamma (k+1)≤B:=by
  apply csSup_le ⟨0,source_zero _⟩
  rintro r ⟨N,a,b,x,h,rfl⟩
  obtain ⟨hmin,hmax,hm,hQ⟩:=h
  have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by have := a.isLt; omega)
  by_cases hsum:x a+x b≤0
  · exact (div_nonpos_of_nonpos_of_nonneg hsum hn.le).trans hB
  have hsum':0<x a+x b:=lt_of_not_ge hsum
  obtain ⟨hb,ha⟩:=source_min_top (show 0<k+1 by omega) hmin hmax hm
  have ha':0<x a:=by linarith
  have hb':x b<0:=by
    by_contra! hnonneg
    have hxnonneg (i:Fin N):0≤x i:=hnonneg.trans (hmin i)
    have hfirst:∑i,x i=0:=by simpa using hm 0 (by omega)
    have hsingle:x a≤∑i,x i:=single_le_sum (fun i _=>hxnonneg i) (mem_univ a)
    linarith
  let t:=(-x b)⁻¹
  have ht:0<t:=inv_pos.mpr (neg_pos.mpr hb')
  let z:Fin N→ℝ:=fun i=>t*x i
  have hzb:z b = -1:=by dsimp[z,t]; field_simp [hb'.ne]
  have hza:1≤z a:=by
    have hh:(-x b)≤x a:=by linarith
    have hhmul:=mul_le_mul_of_nonneg_left hh ht.le
    have he:t*(-x b)=1:=by dsimp[t];field_simp [hb'.ne]
    linarith [show z a=t*x a by rfl]
  have hz:MomentFeasible k a z:=by
    refine ⟨fun i=>?_,⟨b,hzb⟩,hza,?_⟩
    · rw [←hzb]
      exact mul_le_mul_of_nonneg_left (hmin i) ht.le
    · intro j
      dsimp[z]
      have he:2*j.val+3=2*(j.val+1)+1:=by omega
      rw [he]
      simp_rw [mul_pow,←mul_sum,hm (j.val+1) (by omega),mul_zero]
  have hobj:momentObjective a z=x a*(x a+x b)/momentSquareSum x:=by
    have hQz:momentSquareSum z=t^2*momentSquareSum x:=by simp [momentSquareSum,z,mul_pow,mul_sum]
    unfold momentObjective
    rw [hQz]
    dsimp[z,t]
    have hQpos:0<momentSquareSum x:=lt_of_lt_of_le (sq_pos_of_pos ha')
      (single_le_sum (f:=fun i=>x i^2) (fun _ _=>sq_nonneg _) (mem_univ a))
    field_simp [hb'.ne]
    ring
  have hQpos:0<momentSquareSum x:=lt_of_lt_of_le (sq_pos_of_pos ha')
    (single_le_sum (f:=fun i=>x i^2) (fun _ _=>sq_nonneg _) (mem_univ a))
  have hr:(x a+x b)/(N:ℝ)≤momentObjective a z:=by
    rw [hobj]
    exact (div_le_div_iff₀ hn hQpos).2 (by nlinarith [mul_nonneg hsum'.le (sub_nonneg.mpr hQ)])
  obtain ⟨y,hy,hdom⟩:=exists_momentOptimizer hk a z hz
  exact hr.trans (hdom.trans (hOpt N a y hy))

#print axioms source_upper_via_optimizers
end
end WangMomentSharp
