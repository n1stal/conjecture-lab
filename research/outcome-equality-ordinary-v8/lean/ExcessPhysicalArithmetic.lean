module
public import ExcessPhysicalData
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
def zdot (v w:KKind)(a b:D):ℤ:=∑i:D,raw v a i*raw w b i
theorem zdot_row (v:KKind)(a b:D):zdot v v a b=(if a=b then normK v else 0):=row_orth v a b
theorem zdot_comm(v w:KKind)(a b:D):zdot v w a b=zdot w v b a:=by simp[zdot,mul_comm]
theorem square_sum(v w:KKind)(a:D):∑b:D,(zdot v w a b)^2=normK v*normK w:=by
  classical
  have step:(∑b:D,(zdot v w a b)^2)=
      ∑i:D,∑j:D,raw v a i*raw v a j*(∑b:D,raw w b i*raw w b j):=by
    simp only[zdot,pow_two]
    simp_rw[Finset.sum_mul,Finset.mul_sum]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl;intro j _
    apply Finset.sum_congr rfl;intro b _
    ring
  rw[step]
  simp_rw[col_orth]
  have e(i:D):(∑j:D,raw v a i*raw v a j*(if i=j then normK w else 0))=
      raw v a i*raw v a i*normK w:=by
    rw[Finset.sum_eq_single i]
    · simp
    · intro b _ hb;simp[Ne.symm hb]
    · simp
  simp_rw[e,←Finset.sum_mul]
  change zdot v v a a*normK w=normK v*normK w
  rw[zdot_row];simp
def probRaw (v w:KKind)(a b:D):ℝ:=(zdot v w a b:ℝ)^2/(4*(normK v:ℝ)*(normK w:ℝ))
theorem divsum (f:D→ℝ)(c:ℝ):(∑i:D,f i)/c=∑i:D,f i/c:=by
  simp[div_eq_mul_inv,Finset.sum_mul]
theorem prob_nonneg(v w:KKind)(a b:D):0≤probRaw v w a b:=by
  have vp:(0:ℝ)<normK v:=by exact_mod_cast norm_pos v
  have wp:(0:ℝ)<normK w:=by exact_mod_cast norm_pos w
  unfold probRaw;positivity
theorem prob_comm(v w:KKind)(a b:D):probRaw v w a b=probRaw w v b a:=by
  unfold probRaw;rw[zdot_comm];ring
theorem prob_right(v w:KKind)(a:D):∑b:D,probRaw v w a b=1/4:=by
  have vp:(0:ℝ)<normK v:=by exact_mod_cast norm_pos v
  have wp:(0:ℝ)<normK w:=by exact_mod_cast norm_pos w
  unfold probRaw
  rw[←divsum]
  have eq:(∑b:D,(zdot v w a b:ℝ)^2)=((normK v*normK w:ℤ):ℝ):=by
    exact_mod_cast square_sum v w a
  rw[eq,Int.cast_mul]
  field_simp [ne_of_gt vp,ne_of_gt wp]
theorem prob_left(v w:KKind)(b:D):∑a:D,probRaw v w a b=1/4:=by
  simp_rw[prob_comm v w];exact prob_right w v b
theorem prob_total(v w:KKind):∑a:D,∑b:D,probRaw v w a b=1:=by
  simp[prob_right]
end
end ExcessSharp
