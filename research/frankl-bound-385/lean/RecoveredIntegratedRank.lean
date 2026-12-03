import RecoveredCellData
import RecoveredRankBudget
open Real Set MeasureTheory
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
namespace FranklRecovery.Features
open Rank Scalar FranklEntropy
def pieceInt (F:Fin 12→ℝ→ℝ):ℝ:=∑j, ∫t in (cells j).a..(cells j).b,F j t
def rD (n:ℕ)(p:Fin (n+1)→ℝ)(t:ℝ):ℝ:=∑i,dens n i.val t*p i
def rS (n:ℕ)(p:Fin (n+1)→ℝ)(t:ℝ):ℝ:=∑i,surv n i.val t*p i
theorem rD_cont (n:ℕ)(p:Fin (n+1)→ℝ):Continuous (rD n p):=
  continuous_finsetSum _ (fun i _=>(dens_continuous n i.val).mul continuous_const)
theorem rS_cont (n:ℕ)(p:Fin (n+1)→ℝ):Continuous (rS n p):=
  continuous_finsetSum _ (fun i _=>(surv_continuous n i.val).mul continuous_const)
theorem rS_der (n:ℕ)(p:Fin (n+1)→ℝ)(t:ℝ):HasDerivAt (rS n p) (-rD n p t) t:=by
  unfold rS rD
  rw [←Finset.sum_neg_distrib]
  simp_rw [←neg_mul]
  exact HasDerivAt.fun_sum (fun i _=>(hasDerivAt_surv n i.val t).mul_const (p i))
theorem rS_one (n:ℕ)(p:Fin (n+1)→ℝ):rS n p 1=0:=by
  unfold rS
  simp only [show ∀i:Fin (n+1),surv n i.val 1=0 from fun i=>surv_one n i.val (Nat.le_of_lt_succ i.isLt),zero_mul,Finset.sum_const_zero]
theorem rD_integral (n:ℕ)(p:Fin (n+1)→ℝ):
    (∫t in (0:ℝ)..1,rD n p t)=∑i,p i:=by
  unfold rD
  rw [intervalIntegral.integral_finsetSum (fun i _=>((dens_continuous n i.val).mul continuous_const).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_mul_const,dens_integral n i.val (Nat.le_of_lt_succ i.isLt),one_mul]
theorem pieceInt_add (F G:Fin 12→ℝ→ℝ)(hF:∀j,Continuous (F j))(hG:∀j,Continuous (G j)):
    pieceInt (fun j t=>F j t+G j t)=pieceInt F+pieceInt G:=by
  unfold pieceInt
  simp_rw [intervalIntegral.integral_add ((hF _).intervalIntegrable _ _) ((hG _).intervalIntegrable _ _),Finset.sum_add_distrib]
theorem pieceInt_mul (c:ℝ)(F:Fin 12→ℝ→ℝ):
    pieceInt (fun j t=>c*F j t)=c*pieceInt F:=by
  unfold pieceInt
  simp_rw [intervalIntegral.integral_const_mul,Finset.mul_sum]
theorem pieceInt_neg (F:Fin 12→ℝ→ℝ):pieceInt (fun j t=>-F j t)=-pieceInt F:=by
  unfold pieceInt
  simp_rw [intervalIntegral.integral_neg,Finset.sum_neg_distrib]
theorem pieceInt_uniform (F:ℝ→ℝ)(h:Continuous F):
    pieceInt (fun _=>F)=∫t in (0:ℝ)..1,F t:=by
  unfold pieceInt
  simp_rw [(fun j:Fin 12=>(cells_basic j).2.2.2.1),(fun j:Fin 12=>(cells_basic j).2.2.2.2.1)]
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>∫t in (k:ℝ)/12..((k:ℝ)+1)/12,F t)]
  have H:=intervalIntegral.sum_integral_adjacent_intervals
    (μ:=volume) (a:=fun k:ℕ=>(k:ℝ)/12) (n:=12) (fun k _=>h.intervalIntegrable _ _)
  simpa only [Nat.cast_zero,zero_div,Nat.cast_ofNat,div_self (by norm_num : (12:ℝ)≠0),Nat.cast_add,Nat.cast_one] using H
theorem cells_ab (j:Fin 12):(cells j).a<(cells j).b:=by
  rw [(cells_basic j).2.2.2.1,(cells_basic j).2.2.2.2.1]
  linarith
theorem cells_start:(cells 0).a=0:=by rw [(cells_basic _).2.2.2.1];norm_num
theorem cells_finish:(cells (Fin.last 11)).b=1:=by rw [(cells_basic _).2.2.2.2.1];norm_num
theorem cells_adj (j:Fin 11):(cells j.castSucc).b=(cells j.succ).a:=by
  rw [(cells_basic _).2.2.2.2.1,(cells_basic _).2.2.2.1]
  simp [Nat.cast_add]
theorem F_adj (j:Fin 11):(cells j.castSucc).cdf (cells j.castSucc).b=(cells j.succ).cdf (cells j.succ).a:=by
  have H:=congrArg (fun x:ℚ=>(x:ℝ)) (cells_cdf_adj_check j)
  simpa [cells,RCell.toReal,RCell.cdf,CutCell.cdf] using H
theorem G_adj (j:Fin 11):(cells j.castSucc).primitive (cells j.castSucc).b=(cells j.succ).primitive (cells j.succ).a:=by
  have H:=congrArg (fun x:ℚ=>(x:ℝ)) (cells_g_adj_check j)
  simpa [cells,RCell.toReal,RCell.g,CutCell.primitive] using H
theorem F_start:(cells 0).cdf (cells 0).a=0:=by
  simp [CutCell.cdf,cells,RCell.toReal,cells_endpoint_check.1]
theorem G_start:(cells 0).primitive (cells 0).a=0:=by
  simp [CutCell.primitive,cells,RCell.toReal,cells_endpoint_check.2.1]
theorem density_total : pieceInt (fun j _ => (cells j).f)=1:=by
  unfold pieceInt
  simp_rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  have H:=congrArg (fun x:ℚ=>(x:ℝ)) cells_density_check
  rw [List.sum_ofFn] at H
  simpa [cells,RCell.toReal] using H
theorem pieceInt_density_mul (c:ℝ):
    pieceInt (fun j _=>(cells j).f*c)=c:=by
  have E: (fun j:Fin 12=>fun _ :ℝ=>(cells j).f*c)=(fun j=>fun _=>c*(cells j).f):=by
    funext j t;ring
  rw [E,pieceInt_mul,density_total,mul_one]
theorem telescope_cells (A B:Fin 12→ℝ)(hadj:∀j:Fin 11,B j.castSucc=A j.succ):
    ∑j,(B j-A j)=B (Fin.last 11)-A 0:=by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc B,Fin.sum_univ_succ A]
  simp_rw [hadj]
  ring
theorem F_cont (C:CutCell):Continuous C.cdf:=by unfold CutCell.cdf;fun_prop
theorem G_cont (C:CutCell):Continuous C.primitive:=by unfold CutCell.primitive;fun_prop
theorem F_der (C:CutCell)(t:ℝ):HasDerivAt C.cdf C.f t:=by
  convert (((hasDerivAt_id t).sub_const C.a).const_mul C.f).const_add C.F0 using 1
  · ext x;unfold CutCell.cdf;simp only [id_eq]
  · ring
theorem G_der (C:CutCell)(t:ℝ):HasDerivAt C.primitive (C.f*C.bv*t) t:=by
  convert (((((hasDerivAt_id t).pow 2).sub_const (C.a^2)).const_mul (C.f*C.bv)).div_const 2).const_add C.G0 using 1
  · ext x;unfold CutCell.primitive;simp only [Pi.pow_apply,id_eq]
  · norm_num [id_eq];ring

/-- Exact integration by parts for the entire finite rank mixture and an
arbitrary continuous piecewise differentiable cumulative primitive. -/
theorem cumulative_transport (n:ℕ)(p:Fin (n+1)→ℝ)
    (P D:Fin 12→ℝ→ℝ)(hp:∀j,Continuous (P j))(hd:∀j,Continuous (D j))
    (der:∀j t,HasDerivAt (P j) (D j t) t)
    (adj:∀j:Fin 11,P j.castSucc (cells j.castSucc).b=P j.succ (cells j.succ).a)
    (zero:P 0 (cells 0).a=0):
    pieceInt (fun j t=>D j t*rS n p t)=pieceInt (fun j t=>P j t*rD n p t):=by
  have step(j:Fin 12):(∫t in (cells j).a..(cells j).b,D j t*rS n p t)=
      P j (cells j).b*rS n p (cells j).b-P j (cells j).a*rS n p (cells j).a+
        ∫t in (cells j).a..(cells j).b,P j t*rD n p t:=by
    let a:=(cells j).a
    let b:=(cells j).b
    have J:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=a) (b:=b)
      (u:=rS n p) (v:=P j) (u':=fun t=>-rD n p t) (v':=D j)
      (rS_cont n p).continuousOn (hp j).continuousOn
      (fun t _=>rS_der n p t) (fun t _=>der j t)
      ((rD_cont n p).neg.intervalIntegrable _ _) ((hd j).intervalIntegrable _ _)
    simp_rw [neg_mul,mul_comm (rD n p _) (P j _)] at J
    rw [intervalIntegral.integral_neg] at J
    simpa only [a,b,mul_comm (rS n p _) _,sub_neg_eq_add] using J
  unfold pieceInt
  simp_rw [step,Finset.sum_add_distrib]
  have h:=telescope_cells (fun j=>P j (cells j).a*rS n p (cells j).a)
    (fun j=>P j (cells j).b*rS n p (cells j).b) (fun j=>by rw [adj j,cells_adj j])
  simp only [cells_finish,rS_one,zero,zero_mul,mul_zero,sub_zero] at h
  rw [h,zero_add]
theorem late_transport (n:ℕ)(p:Fin (n+1)→ℝ):
    pieceInt (fun j t=>(cells j).f*rS n p t)=pieceInt (fun j t=>(cells j).cdf t*rD n p t):=
  cumulative_transport n p (fun j=>(cells j).cdf) (fun j _=>(cells j).f)
    (fun j=>F_cont _) (fun _=>continuous_const) (fun j t=>F_der _ _) F_adj F_start
theorem V_transport (n:ℕ)(p:Fin (n+1)→ℝ):
    pieceInt (fun j t=>(cells j).f*(cells j).bv*t*rS n p t)=
      pieceInt (fun j t=>(cells j).primitive t*rD n p t):=
  cumulative_transport n p (fun j=>(cells j).primitive) (fun j t=>(cells j).f*(cells j).bv*t)
    (fun j=>G_cont _) (fun j=>by fun_prop) (fun j t=>G_der _ _) G_adj G_start
theorem V_charge (j:Fin 12):
    (cells j).cv=pieceInt (fun k t=>(cells k).f*(cells k).bv^2*t*(1-t)):=by
  unfold pieceInt
  have H(k:Fin 12): (∫t in (cells k).a..(cells k).b,(cells k).f*(cells k).bv^2*t*(1-t))=
    (cells k).f*(cells k).bv^2*(((cells k).b^2/2-(cells k).b^3/3)-((cells k).a^2/2-(cells k).a^3/3)):=by
    let C:=cells k
    let P(t:ℝ):ℝ:=C.f*C.bv^2*(t^2/2-t^3/3)
    have dp(t:ℝ):HasDerivAt P (C.f*C.bv^2*t*(1-t)) t:=by
      unfold P
      convert ((((hasDerivAt_id t).pow 2).div_const 2).sub (((hasDerivAt_id t).pow 3).div_const 3)).const_mul (C.f*C.bv^2) using 1
      · ext x;simp only [Pi.pow_apply,id_eq,Pi.sub_apply]
      · norm_num [id_eq];ring
    have c:Continuous (fun t:ℝ=>C.f*C.bv^2*t*(1-t)):=by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>dp t) (c.intervalIntegrable _ _)]
    unfold P C;ring
  simp_rw [H]
  have E:=congrArg (fun x:ℚ=>(x:ℝ)) (cv_check j)
  rw [List.sum_ofFn] at E
  simpa [cells,RCell.toReal] using E
theorem V_charge_total:
    pieceInt (fun j _=>(cells j).cv)=pieceInt (fun k t=>(cells k).f*(cells k).bv^2*t*(1-t)):=by
  let c:=pieceInt (fun k t=>(cells k).f*(cells k).bv^2*t*(1-t))
  have E: (fun j:Fin 12=>fun _ :ℝ=>(cells j).cv)=(fun _=>fun _=>c):=by
    funext j t; exact V_charge j
  rw [E,pieceInt_uniform _ continuous_const,intervalIntegral.integral_const,smul_eq_mul]
  ring
#print axioms late_transport
#print axioms V_transport
#print axioms V_charge_total
end FranklRecovery.Features
