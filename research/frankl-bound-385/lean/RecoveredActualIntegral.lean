import RecoveredScoreIntegral
import RecoveredCoreEndpoint
open Real Set MeasureTheory
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FranklRecovery.Features
open Rank Scalar FranklEntropy
variable {V:Type}[Fintype V][Nonempty V]

theorem oavg_sub (n:ℕ)(F G:Equiv.Perm (Fin n)→ℝ):
    oavg n (fun σ=>F σ-G σ)=oavg n F-oavg n G:=by
  unfold oavg
  rw [Finset.sum_sub_distrib,sub_div]

theorem raw_expand {n:ℕ}(S:RankScores n)(j:Fin 12)(t:ℝ):
    S.raw j t=rD n S.base t+(cells j).f*(1-t)*rD n S.early t+
      (cells j).cdf t*rD n S.late t+2*(cells j).f*(cells j).bu*t*(1-t)*rD n S.du t+
      2*q*(cells j).primitive t*rD n S.kv t-(n+1:ℕ)*(cells j).f*(cells j).bu^2*t*(1-t)-
      (n+1:ℕ)*q*(cells j).cv+∑i,(cells j).flow i*rD n (S.probe i) t:=by
  unfold RankScores.raw
  conv_lhs => simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  -- Fixed eight fields, not a proof by sampling.
  change _ = _
  simp only [RankScores.rawParts,Fin.val_zero,Fin.val_succ]
  ring

theorem physical_expand {n:ℕ}(S:RankScores n)(j:Fin 12)(t:ℝ):
    S.physical j t=(cells j).f*(∑i,S.base i)+(cells j).f*(1-t)*rD n S.early t+
      (cells j).f*rS n S.late t+2*(cells j).f*(cells j).bu*t*(1-t)*rD n S.du t+
      2*q*(cells j).f*(cells j).bv*t*rS n S.kv t-(n+1:ℕ)*(cells j).f*(cells j).bu^2*t*(1-t)-
      (n+1:ℕ)*q*(cells j).f*(cells j).bv^2*t*(1-t):=by
  unfold RankScores.physical
  conv_lhs => simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [RankScores.physicalParts,Fin.val_zero,Fin.val_succ]
  ring

theorem rD_add (n:ℕ)(p q:Fin (n+1)→ℝ)(t:ℝ):
    rD n (fun i=>p i+q i) t=rD n p t+rD n q t:=by
  unfold rD;simp_rw [mul_add,Finset.sum_add_distrib]
theorem rD_sub (n:ℕ)(p q:Fin (n+1)→ℝ)(t:ℝ):
    rD n (fun i=>p i-q i) t=rD n p t-rD n q t:=by
  unfold rD;simp_rw [mul_sub,Finset.sum_sub_distrib]
theorem rD_mul (n:ℕ)(p:Fin (n+1)→ℝ)(t c:ℝ):
    rD n (fun i=>c*p i) t=c*rD n p t:=by
  unfold rD;rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>by ring)
theorem rD_sum {A:Type}[Fintype A](n:ℕ)(p:A→Fin (n+1)→ℝ)(t:ℝ):
    rD n (fun i=>∑a,p a i) t=∑a,rD n (p a) t:=by
  unfold rD;simp_rw [Finset.mul_sum];rw [Finset.sum_comm]

theorem rankScoresRaw {n:ℕ}(X:Equiv.Perm (Fin (n+1))→Fin (n+1)→Profile)(j:Fin 12)(t:ℝ):
    (rankScoresOf X).raw j t=oavg (n+1) (fun σ=>∑i,dens n i.val t*(cells j).rawScore (X σ i) t):=by
  rw [oavg_sum]
  simp_rw [oavg_mul]
  rw [raw_expand]
  let C:=cells j
  have H(i:Fin (n+1)):oavg (n+1) (fun σ=>C.rawScore (X σ i) t)=
    (rankScoresOf X).base i+C.f*(1-t)*(rankScoresOf X).early i+
      C.cdf t*(rankScoresOf X).late i+
      C.f*t*(1-t)*(2*C.bu*(rankScoresOf X).du i-C.bu^2)+
      2*q*C.primitive t*(rankScoresOf X).kv i-q*C.cv+
      ∑k,C.flow k*(rankScoresOf X).probe k i:=by
    unfold CutCell.rawScore
    simp only [rankScoresOf]
    simp only [oavg_add,oavg_sub,oavg_mul,oavg_const,oavg_sum]
  change _=rD n (fun i=>oavg (n+1) (fun σ=>C.rawScore (X σ i) t)) t
  simp_rw [H]
  simp only [rD_add,rD_sub,rD_mul,rD_const,rD_sum]
  try simp_rw [rD_add,rD_sub,rD_mul,rD_const,rD_sum]
  unfold C
  ring

theorem rankScoresPhysical {n r:ℕ}(P:Law V)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (j:Fin 12)(t:ℝ):
    (rankScoresOf (coreProfile P read tail)).physical j t=
      (cells j).f*corePhysicalAt n P read tail t (cells j).bu (cells j).bv:=by
  rw [physical_expand]
  unfold corePhysicalAt coreBaseAvg coreRank rankScoresOf rD rS
  rw [oavg_sum]
  ring

theorem rawIntegral_avg {n:ℕ}(X:Equiv.Perm (Fin (n+1))→Fin (n+1)→Profile)(j:Fin 12):
    (∫t in (cells j).a..(cells j).b,(rankScoresOf X).raw j t)=
      oavg (n+1) (fun σ=>∫t in (cells j).a..(cells j).b,∑i,dens n i.val t*(cells j).rawScore (X σ i) t):=by
  simp_rw [rankScoresRaw]
  unfold oavg
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum]
  intro σ _
  exact (continuous_finsetSum _ (fun i _=>(dens_continuous n i.val).mul (rawScore_continuous _ _))).intervalIntegrable _ _

theorem rawIntegral_lower {n:ℕ}(X:Equiv.Perm (Fin (n+1))→Fin (n+1)→Profile)
    (hdu:∀σ k,0≤(X σ k).du)(hkv:∀σ k,0≤(X σ k).kv)
    (hf:∀σ k j,endpointFloor j≤(epData j).toReal.score (X σ k)):
    (n+1:ℕ)*((∑j:Fin 24,endpointFloor j)/24)≤pieceInt (rankScoresOf X).raw:=by
  have hp(j:Fin 12)(σ:Equiv.Perm (Fin (n+1))):
      (n+1:ℕ)*(1/12)*(endpointFloor (leftEnd j)+endpointFloor (rightEnd j))/2≤
        ∫t in (cells j).a..(cells j).b,∑i,dens n i.val t*(cells j).rawScore (X σ i) t:=by
    obtain ⟨h0,h1,h2,ha,hb,_⟩:=cells_basic j
    have a0:0≤(cells j).a:=by rw [ha];positivity
    have b1:(cells j).b≤1:=by
      rw [hb]
      have E:(j.val:ℝ)≤11:=by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
      linarith
    have H:=integrate_cell_lower n (cells j) (X σ) (endpointFloor (leftEnd j))
      (endpointFloor (rightEnd j)) a0 (cells_ab j) b1 h0 h1 h2 (hdu σ) (hkv σ)
      (fun i=>by rw [cells_left];exact hf σ i _) (fun i=>by rw [cells_right];exact hf σ i _)
    have W:(cells j).b-(cells j).a=1/12:=by rw [ha,hb];ring
    rwa [W] at H
  have each(j:Fin 12):(n+1:ℕ)*(1/12)*(endpointFloor (leftEnd j)+endpointFloor (rightEnd j))/2≤
      ∫t in (cells j).a..(cells j).b,(rankScoresOf X).raw j t:=by
    rw [rawIntegral_avg]
    have H:=oavg_mono (n+1) _ _ (hp j)
    rwa [oavg_const] at H
  unfold pieceInt
  have H:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>each j)
  have E:(∑j:Fin 12,(endpointFloor (leftEnd j)+endpointFloor (rightEnd j)))=
      ∑j:Fin 24,endpointFloor j:=by
    simp [Fin.sum_univ_succ,leftEnd,rightEnd]
    ring
  have Heq: (∑j:Fin 12,(n+1:ℕ)*(1/12)*(endpointFloor (leftEnd j)+endpointFloor (rightEnd j))/2)=
      (n+1:ℕ)*((∑j:Fin 24,endpointFloor j)/24):=by
    calc
      _=((n+1:ℕ)/24)*(∑j:Fin 12,(endpointFloor (leftEnd j)+endpointFloor (rightEnd j))):=by
        rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun _ _=>by ring)
      _=_:=by rw [E];ring
  rwa [Heq] at H

#print axioms rankScoresRaw
#print axioms rankScoresPhysical
#print axioms rawIntegral_lower
end FranklRecovery.Features
