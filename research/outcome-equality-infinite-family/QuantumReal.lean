module
public import SmellsCore
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace HLSmells
open scoped BigOperators
noncomputable section
abbrev Vec:=O→ℝ
def dp (x y:Vec):ℝ:=∑i,x i*y i
def nsq (v:Vec):ℝ:=∑i,(v i)^2
/-- Right multiplication by 1,i,j,k in the real quaternion basis. -/
def rot (v:Vec) (c:O):Vec:=
  ![![v 0,v 1,v 2,v 3],![-v 1,v 0,v 3,-v 2],
    ![-v 2,-v 3,v 0,v 1],![-v 3,v 2,-v 1,v 0]] c
theorem sameRotation (x y:Vec) (c:O):dp (rot x c) (rot y c)=dp x y:=by
  fin_cases c <;>simp [dp,rot,Fin.sum_univ_succ] <;>ring
theorem rowOrth (v:Vec) (c d:O):dp (rot v c) (rot v d)=if c=d then nsq v else 0:=by
  fin_cases c <;>fin_cases d <;>simp [dp,rot,nsq,Fin.sum_univ_succ] <;>ring
theorem rot_norm (v:Vec) (c:O):nsq (rot v c)=nsq v:=by
  fin_cases c <;>simp [nsq,rot,Fin.sum_univ_succ] <;>ring
theorem parseval (x v:Vec):∑c:O,(dp x (rot v c))^2=nsq x*nsq v:=by
  simp [nsq,dp,rot,Fin.sum_univ_succ];ring
theorem dp_comm (x y:Vec):dp x y=dp y x:=by unfold dp;simp [mul_comm]
theorem divsum (f:O→ℝ) (c:ℝ):(∑i,f i)/c=∑i,f i/c:=by
  simp only [div_eq_mul_inv,Finset.sum_mul]
def basis (v:Vec) (c:O) :Vec:=fun k=>rot v c k/Real.sqrt (nsq v)
def unitBell (i j:O):ℝ:=if i=j then 1/2 else 0
theorem unitBell_normalized:(∑i:O,∑j:O,unitBell i j ^2)=1:=by
  simp [unitBell];norm_num
theorem basis_orthonormal (v:Vec) (hv:0<nsq v) (c d:O):
  dp (basis v c) (basis v d) = if c=d then 1 else 0:=by
  have he:dp (basis v c) (basis v d)=dp (rot v c) (rot v d) / (Real.sqrt (nsq v))^2:=by
    simp only [basis,dp,divsum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,rowOrth,Real.sq_sqrt hv.le]
  split <;>simp [ne_of_gt hv]
/-- Direct Born rule for product rank-one projective measurements on |Phi_4>. -/
def physBorn (A B:O→Vec) (c d:O):ℝ:=
  (∑i:O,∑j:O,unitBell i j*A c i*B d j)^2
def prob (x y:Vec) (c d:O):ℝ:=dp (rot x c) (rot y d)^2/(4*nsq x*nsq y)
theorem born_exact (x y:Vec) (hx:0<nsq x) (hy:0<nsq y) (c d:O):
    physBorn (basis x) (basis y) c d=prob x y c d:=by
  have ha: (∑i:O,∑j:O,unitBell i j*basis x c i*basis y d j)=
      dp (rot x c) (rot y d)/(2*Real.sqrt (nsq x)*Real.sqrt (nsq y)):=by
    unfold dp
    rw [divsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [unitBell,basis];ring
    · intro j _ hj;simp [unitBell,Ne.symm hj]
    · simp
  unfold physBorn prob
  rw [ha,div_pow]
  congr 1
  rw [mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  ring
theorem marginalR (x y:Vec) (hx:0<nsq x) (hy:0<nsq y) (c:O):
  ∑d:O,prob x y c d=1/4:=by
  simp only [prob,←divsum,parseval,rot_norm]
  field_simp [ne_of_gt hx,ne_of_gt hy]
theorem marginalL (x y:Vec) (hx:0<nsq x) (hy:0<nsq y) (d:O):
  ∑c:O,prob x y c d=1/4:=by
  simp only [prob,←divsum]
  simp_rw [dp_comm (rot x _) (rot y d)]
  rw [parseval,rot_norm]
  field_simp [ne_of_gt hx,ne_of_gt hy]
theorem equality_value (x y:Vec):(∑c:O,prob x y c c)=dp x y^2/(nsq x*nsq y):=by
  simp [prob,sameRotation]
  ring
end
end HLSmells
