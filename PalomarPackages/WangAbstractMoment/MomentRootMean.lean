module
public import MomentTailNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Polynomial Real Set Finset
open scoped BigOperators
namespace WangMomentSharp

theorem log_one_minus_lower (R z:ℝ)(hR:1<R)(hz0:0≤z)(hz1:z≤1) :
    Real.log R-z/(R-1)≤Real.log (R-z) := by
  have hR0 : 0<R:=by linarith
  have hp : 0<R-z:=by linarith
  have h:=Real.log_le_sub_one_of_pos (div_pos hR0 hp)
  rw [Real.log_div hR0.ne' hp.ne'] at h
  have hh : R/(R-z)-1=z/(R-z):=by field_simp;ring
  rw [hh] at h
  have hle:z/(R-z)≤z/(R-1):=div_le_div_of_nonneg_left hz0 (by linarith) (by linarith)
  linarith

theorem root_sum_log_bound (n:ℕ)(z:Fin n→ℝ)(hz0:∀i,0≤z i)(hz1:∀i,z i≤1)
    (R B:ℝ)(hR:1<R)(hup:0<B)(hB: (∏ i : Fin n, (R-z i))≤B):
    (R-1)*((n:ℝ)*Real.log R-Real.log B) ≤ ∑ i : Fin n, z i := by
  have hp(i:Fin n):0<R-z i:=by linarith [hz1 i]
  have hlog := Real.strictMonoOn_log.monotoneOn
      (Set.mem_Ioi.mpr (Finset.prod_pos (fun i _=>hp i)))
      (Set.mem_Ioi.mpr hup) hB
  rw [Real.log_prod (fun i _=>(hp i).ne')] at hlog
  have low:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin n)))=>
    log_one_minus_lower R (z i) hR (hz0 i) (hz1 i))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div] at low
  have h :(n:ℝ)*Real.log R-Real.log B≤(∑ i : Fin n, z i)/(R-1):=by linarith
  exact (le_div_iff₀ (by linarith : 0<R-1)).1 h |>.trans_eq' (by ring)

theorem normalized_cheb_outside (p:ℝ[X])(n:ℕ)(θ M:ℝ)
    (hθ:1≤Real.cosh θ)(hM:0<M)(hd:p.natDegree≤n)
    (hb:∀ x∈Set.Icc 0 1, |p.eval x|≤M):
    p.eval ((1+Real.cosh θ)/2)≤M*Real.cosh ((n:ℝ)*θ) := by
  let L:ℝ[X]:=C (1/2)*X+C (1/2)
  let q:ℝ[X]:=C M⁻¹*p.comp L
  have hqdeg:q.natDegree≤n:=by
    have hmul : (C M⁻¹ * p.comp L).natDegree ≤ (C M⁻¹).natDegree+(p.comp L).natDegree:=natDegree_mul_le
    simp only [natDegree_C,zero_add] at hmul
    calc
      q.natDegree≤(p.comp L).natDegree:=hmul
      _≤p.natDegree*L.natDegree:=natDegree_comp_le
      _≤n*1:=Nat.mul_le_mul hd (affine_natDegree_le_one _ _)
      _=n:=Nat.mul_one _
  have hqd:q.degree≤n:=degree_le_natDegree.trans (by exact_mod_cast hqdeg)
  have heval (x:ℝ):q.eval x=M⁻¹*p.eval ((1+x)/2):=by
    simp only [q,L,eval_mul,eval_C,eval_comp,eval_add,eval_X]
    rw [show (1/2:ℝ)*x+1/2=(1+x)/2 by ring]
  have hqb (x:ℝ)(hx:x∈Set.Icc (-1:ℝ) 1):|q.eval x|≤1:=by
    rw [heval,abs_mul,abs_inv,abs_of_pos hM]
    exact (inv_mul_le_one₀ hM).2 (hb _ ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have h:=cheb_outside q n θ hθ hqd hqb
  rw [heval] at h
  have hh:=mul_le_mul_of_nonneg_left h hM.le
  rwa [←mul_assoc,mul_inv_cancel₀ hM.ne',one_mul] at hh

theorem log_root_mean (n:ℕ)(z:Fin n→ℝ)(hz0:∀i,0≤z i)(hz1:∀i,z i≤1)
    (p:ℝ[X])(hp:p=(∏ i : Fin n, (X-C (z i))))
    (M:ℝ)(hM:0<M)(hd:p.natDegree≤n)(hb:∀ x∈Set.Icc 0 1,|p.eval x|≤M)
    (θ:ℝ)(hθ:1<Real.cosh θ) :
    (((1+Real.cosh θ)/2)-1)*
      ((n:ℝ)*Real.log ((1+Real.cosh θ)/2)-Real.log (M*Real.cosh ((n:ℝ)*θ)))≤∑ i : Fin n, z i := by
  have h:=normalized_cheb_outside p n θ M hθ.le hM hd hb
  rw [hp,eval_prod] at h
  simp only [eval_sub,eval_X,eval_C] at h
  apply root_sum_log_bound n z hz0 hz1 _ _ (by linarith) _ h
  exact mul_pos hM (Real.cosh_pos _)

#print axioms log_root_mean
end WangMomentSharp
