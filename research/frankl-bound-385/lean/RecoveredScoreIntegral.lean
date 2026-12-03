import RecoveredIntegratedRank
open Real Set MeasureTheory
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FranklRecovery.Features
open Rank Scalar FranklEntropy
structure RankScores (n:ℕ) where
  base:Fin (n+1)→ℝ
  early:Fin (n+1)→ℝ
  late:Fin (n+1)→ℝ
  du:Fin (n+1)→ℝ
  kv:Fin (n+1)→ℝ
  probe:Fin 14→Fin (n+1)→ℝ

def RankScores.rawParts {n:ℕ}(S:RankScores n)(j:Fin 12)(t:ℝ)(i:Fin 8):ℝ :=
  let C:=cells j
  match i.val with
  |0=>rD n S.base t
  |1=>C.f*(1-t)*rD n S.early t
  |2=>C.cdf t*rD n S.late t
  |3=>2*C.f*C.bu*t*(1-t)*rD n S.du t
  |4=>2*q*C.primitive t*rD n S.kv t
  |5=>-(n+1:ℕ)*C.f*C.bu^2*t*(1-t)
  |6=>-(n+1:ℕ)*q*C.cv
  |_=>∑k,C.flow k*rD n (S.probe k) t
def RankScores.physicalParts {n:ℕ}(S:RankScores n)(j:Fin 12)(t:ℝ)(i:Fin 8):ℝ :=
  let C:=cells j
  match i.val with
  |0=>C.f*(∑i,S.base i)
  |1=>C.f*(1-t)*rD n S.early t
  |2=>C.f*rS n S.late t
  |3=>2*C.f*C.bu*t*(1-t)*rD n S.du t
  |4=>2*q*C.f*C.bv*t*rS n S.kv t
  |5=>-(n+1:ℕ)*C.f*C.bu^2*t*(1-t)
  |6=>-(n+1:ℕ)*q*C.f*C.bv^2*t*(1-t)
  |_=>0
def RankScores.raw {n:ℕ}(S:RankScores n)(j:Fin 12)(t:ℝ):ℝ:=∑i,S.rawParts j t i
def RankScores.physical {n:ℕ}(S:RankScores n)(j:Fin 12)(t:ℝ):ℝ:=∑i,S.physicalParts j t i

theorem pieceInt_sum {I:Type}[Fintype I](F:I→Fin 12→ℝ→ℝ)(h:∀i j,Continuous (F i j)):
    pieceInt (fun j t=>∑i,F i j t)=∑i,pieceInt (F i):=by
  unfold pieceInt
  simp_rw [intervalIntegral.integral_finsetSum (fun i _=>(h i _).intervalIntegrable _ _)]
  rw [Finset.sum_comm]

attribute [local fun_prop] rD_cont rS_cont F_cont G_cont
theorem rawParts_cont {n:ℕ}(S:RankScores n)(i:Fin 8)(j:Fin 12):
    Continuous (fun t=>S.rawParts j t i):=by
  fin_cases i
  · exact rD_cont n S.base
  · change Continuous (fun t=>(cells j).f*(1-t)*rD n S.early t)
    fun_prop
  · exact (F_cont _).mul (rD_cont _ _)
  · change Continuous (fun t=>2*(cells j).f*(cells j).bu*t*(1-t)*rD n S.du t)
    fun_prop
  · exact ((G_cont _).const_mul _).mul (rD_cont _ _)
  · change Continuous (fun t=>-(n+1:ℕ)*(cells j).f*(cells j).bu^2*t*(1-t))
    fun_prop
  · exact continuous_const
  · change Continuous (fun t=>∑k,(cells j).flow k*rD n (S.probe k) t)
    exact continuous_finsetSum _ (fun k _=>(rD_cont _ _).const_mul _)
theorem physParts_cont {n:ℕ}(S:RankScores n)(i:Fin 8)(j:Fin 12):
    Continuous (fun t=>S.physicalParts j t i):=by
  fin_cases i
  · exact continuous_const
  · change Continuous (fun t=>(cells j).f*(1-t)*rD n S.early t)
    fun_prop
  · exact (rS_cont _ _).const_mul _
  · change Continuous (fun t=>2*(cells j).f*(cells j).bu*t*(1-t)*rD n S.du t)
    fun_prop
  · change Continuous (fun t=>2*q*(cells j).f*(cells j).bv*t*rS n S.kv t)
    fun_prop
  · change Continuous (fun t=>-(n+1:ℕ)*(cells j).f*(cells j).bu^2*t*(1-t))
    fun_prop
  · change Continuous (fun t=>-(n+1:ℕ)*q*(cells j).f*(cells j).bv^2*t*(1-t))
    fun_prop
  · exact continuous_const

theorem rawPhys_part {n:ℕ}(S:RankScores n)(i:Fin 7):
    pieceInt (fun j t=>S.rawParts j t i.castSucc)=pieceInt (fun j t=>S.physicalParts j t i.castSucc):=by
  fin_cases i
  · change pieceInt (fun _=>rD n S.base)=pieceInt (fun j _=>(cells j).f*(∑i,S.base i))
    rw [pieceInt_uniform _ (rD_cont n S.base),rD_integral,pieceInt_density_mul]
  · rfl
  · exact (late_transport n S.late).symm
  · rfl
  · have H:=V_transport n S.kv
    have T:=congrArg (fun v:ℝ=>2*q*v) H
    rw [←pieceInt_mul,←pieceInt_mul] at T
    change pieceInt (fun j t=>2*q*(cells j).primitive t*rD n S.kv t)=
      pieceInt (fun j t=>2*q*(cells j).f*(cells j).bv*t*rS n S.kv t)
    convert T.symm using 1
    · congr 1;funext j t;ring
    · congr 1;funext j t;ring
  · rfl
  · have H:=V_charge_total
    have T:=congrArg (fun v:ℝ=>-(n+1:ℕ)*q*v) H
    rw [←pieceInt_mul,←pieceInt_mul] at T
    change pieceInt (fun j _=>-(n+1:ℕ)*q*(cells j).cv)=
      pieceInt (fun j t=>-(n+1:ℕ)*q*(cells j).f*(cells j).bv^2*t*(1-t))
    convert T using 1
    congr 1;funext j t;ring

theorem rawPhys_integral {n:ℕ}(S:RankScores n):
    pieceInt S.raw=pieceInt S.physical+
      pieceInt (fun j t=>∑i,(cells j).flow i*rD n (S.probe i) t):=by
  unfold RankScores.raw RankScores.physical
  rw [pieceInt_sum _ (rawParts_cont S),pieceInt_sum _ (physParts_cont S)]
  rw [Fin.sum_univ_castSucc (fun i:Fin 8=>pieceInt (fun j t=>S.rawParts j t i)),
      Fin.sum_univ_castSucc (fun i:Fin 8=>pieceInt (fun j t=>S.physicalParts j t i))]
  simp_rw [rawPhys_part]
  change (∑i:Fin 7,pieceInt (fun j t=>S.physicalParts j t i.castSucc))+
    pieceInt (fun j t=>∑i,(cells j).flow i*rD n (S.probe i) t)=
      (∑i:Fin 7,pieceInt (fun j t=>S.physicalParts j t i.castSucc))+pieceInt (fun _ _=>0)+_
  have Z:pieceInt (fun (_:Fin 12) (_:ℝ)=>(0:ℝ))=0:=by simp [pieceInt]
  rw [Z,add_zero]

theorem rD_const (n:ℕ)(t c:ℝ):rD n (fun _=>c) t=(n+1:ℕ)*c:=by
  unfold rD
  rw [←Finset.sum_mul,rankDens_sum_fin]

def rankScoresOf {n:ℕ}(X:Equiv.Perm (Fin (n+1))→Fin (n+1)→Profile):RankScores n:=
  ⟨fun i=>oavg (n+1) (fun σ=>(X σ i).base),
    fun i=>oavg (n+1) (fun σ=>(X σ i).early),
    fun i=>oavg (n+1) (fun σ=>(X σ i).late+(X σ i).amp^2/2),
    fun i=>oavg (n+1) (fun σ=>(X σ i).du),
    fun i=>oavg (n+1) (fun σ=>(X σ i).kv),
    fun k i=>oavg (n+1) (fun σ=>(X σ i).probes k)⟩

#print axioms rawPhys_integral
end FranklRecovery.Features
