module
public import SNkComplete

@[expose] public section
open Finset Matrix
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

/-- Positive semidefinite correlation budget in the R²=3/2 chart. -/
def budgetAForm (u:ℝ) : ℝ := 6*(1-u)^2/(4-3*u^2)

theorem budgetA_decreasing {u v:ℝ} (hv:0≤v)(hu:v≤u)(h1:u≤1) :
    budgetAForm u≤budgetAForm v := by
  have uv:u^2≤1:=by nlinarith [sq_nonneg (u-1), mul_nonneg (sub_nonneg.mpr h1) (show 0≤u+1 by linarith)]
  have vv:v^2≤1:=by nlinarith [mul_nonneg (show 0≤1-v by linarith) (show 0≤v+1 by linarith)]
  unfold budgetAForm
  apply (div_le_div_iff₀ (by linarith :0<4-3*u^2) (by linarith :0<4-3*v^2)).2
  have p:0≤6*(u-v)*(6*(1-u)*(1-v)+(1-u)+(1-v)):=by
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (sub_nonneg.mpr (hu.trans h1))) (sub_nonneg.mpr h1)) (sub_nonneg.mpr (hu.trans h1)))
  nlinarith only [p]

/-- Exact scalar supporting inequality at the maximal mixed active four-set. -/
theorem budgetA_tangent {t:ℝ}(ht:1/3≤t) :
    budgetAForm (1/(3*t))≤(3/2)*t^2-1/8 := by
  have tp:0<t:=by linarith
  have t0:t≠0:=ne_of_gt tp
  have hd:0<4-3*(1/(3*t))^2:=by
    have hh:1/(3*t)≤1:=(div_le_one (by positivity)).2 (by linarith)
    have hn:0≤1/(3*t):=by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤1/(3*t)+1 by positivity)]
  unfold budgetAForm
  apply (div_le_iff₀ hd).2
  have hp:0≤12*t^2+12*t-5:=by nlinarith [sq_nonneg (t-1/3)]
  have hs:0≤(2*t-1)^2*(12*t^2+12*t-5):=mul_nonneg (sq_nonneg _) hp
  have he:(((3/2)*t^2-1/8)*(4-3*(1/(3*t))^2)-6*(1-1/(3*t))^2)*(8*t^2)=
      (2*t-1)^2*(12*t^2+12*t-5):=by
    field_simp [t0]
    ring
  have hn:0≤(((3/2)*t^2-1/8)*(4-3*(1/(3*t))^2)-6*(1-1/(3*t))^2)*(8*t^2):=by rw [he];exact hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hn (by positivity :0<8*t^2))

theorem budgetB_tangent {t:ℝ}(ht:0≤t) :
    (t-1)/(t+1)≤(t^2+2)/18 := by
  have hp:0<t+1:=by linarith
  apply (div_le_iff₀ hp).2
  have h:0≤(t-2)^2*(t+5):=mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [h]

/-- Exact ratio comparison in the low-α branch. -/
theorem low_ratio {a u:ℝ}(ha:1<a)(ha2:a≤2)(hu:0≤u)(hu1:u≤1) :
    let s:=4*a/(3*(14-a))
    s^2/((a-1)*(u^2+2*s)) ≥ (4/81)/(u^2+4/9) := by
  dsimp
  have ap:0<a:=by linarith
  have h14:0<14-a:=by linarith
  have hs:0<4*a/(3*(14-a)):=by positivity
  apply (div_le_div_iff₀ (by positivity :0<u^2+4/9)
    (mul_pos (by linarith :0<a-1) (by positivity :0<u^2+2*(4*a/(3*(14-a)))))).2
  have hbase:0≤8*a*(7-a):=mul_nonneg (by positivity) (by linarith)
  have hend:0≤294-133*a-5*a^2:=by nlinarith [mul_nonneg (show 0≤2-a by linarith) (show 0≤2+a by linarith)]
  have usq:0≤1-u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (show 0≤1+u by linarith)]
  have hbr:0≤8*a*(7-a)+(3*a^2-189*a+294)*u^2:=by
    have he:8*a*(7-a)+(3*a^2-189*a+294)*u^2 =
        (1-u^2)*(8*a*(7-a))+u^2*(294-133*a-5*a^2):=by ring
    rw [he]
    exact add_nonneg (mul_nonneg usq hbase) (mul_nonneg (sq_nonneg _) hend)
  have hp:0≤(2-a)*(8*a*(7-a)+(3*a^2-189*a+294)*u^2):=mul_nonneg (sub_nonneg.mpr ha2) hbr
  have hd:0<(81:ℝ)*3*(14-a)^2/4:=by positivity
  have he:((4*a/(3*(14-a)))^2*(u^2+4/9)-(4/81)*((a-1)*(u^2+2*(4*a/(3*(14-a))))))*(81*3*(14-a)^2/4)=
      (2-a)*(8*a*(7-a)+(3*a^2-189*a+294)*u^2):=by
    field_simp [ne_of_gt h14]
    ring
  have hn:0≤((4*a/(3*(14-a)))^2*(u^2+4/9)-(4/81)*((a-1)*(u^2+2*(4*a/(3*(14-a))))))*(81*3*(14-a)^2/4):=by rw [he];exact hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hn hd)

theorem low_base {u:ℝ}(hu:0≤u)(hu1:u≤1) :
    3*u^2*(u^2+4/9)*(1-u)^2 ≤ (4/81)*(4-3*u^2) := by
  have uSq:u^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (show 0≤1+u by linarith)]
  have sqB:(3*u-1)^2≤4:=by nlinarith [mul_nonneg (show 0≤2-(3*u-1) by linarith) (show 0≤2+(3*u-1) by linarith)]
  have hu2:u^2≤u:=by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
  have hh:3*u^2*(3*u-1)^2-12*u-4≤0:=by
    have p:=mul_nonneg (show 0≤3*u^2 by positivity) (sub_nonneg.mpr sqB)
    nlinarith only [p,hu2]
  have h:0≤-(3*u-2)^2*(3*u^2*(3*u-1)^2-12*u-4):=
    by nlinarith [mul_nonneg (sq_nonneg (3*u-2)) (neg_nonneg.mpr hh)]
  nlinarith only [h]

theorem budgetA_low_form {a u:ℝ}(ha:1<a)(ha2:a≤2)(hu:0<u)(hu1:u≤1) :
    let s:=4*a/(3*(14-a))
    budgetAForm u≤2*s^2/((a-1)*u^2*(u^2+2*s)) := by
  dsimp
  have ap:0<a:=by linarith
  have h14:0<14-a:=by linarith
  have hs:0<4*a/(3*(14-a)):=by positivity
  have hd:0<4-3*u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (show 0≤1+u by linarith)]
  have d0:0<u^2*(u^2+4/9):=by positivity
  have base:budgetAForm u≤2*(4/81)/(u^2*(u^2+4/9)):=by
    unfold budgetAForm
    apply (div_le_div_iff₀ hd d0).2
    nlinarith only [low_base hu.le hu1]
  apply base.trans
  have p:=low_ratio ha ha2 hu.le hu1
  dsimp at p
  have eu:(2:ℝ)/u^2≥0:=by positivity
  have eq1:(2:ℝ)*(4/81)/(u^2*(u^2+4/9))=
      (2/u^2)*((4/81)/(u^2+4/9)):=by field_simp [ne_of_gt hu]
  have eq2:2*(4*a/(3*(14-a)))^2/((a-1)*u^2*(u^2+2*(4*a/(3*(14-a))))) =
      (2/u^2)*((4*a/(3*(14-a)))^2/((a-1)*(u^2+2*(4*a/(3*(14-a)))))):=by
    have hh:0<u^2+2*(4*a/(3*(14-a))):=by positivity
    field_simp [ne_of_gt hu,ne_of_gt h14,ne_of_gt (show 0<a-1 by linarith),ne_of_gt hh]
  rw [eq1,eq2]
  exact mul_le_mul_of_nonneg_left p eu

#print axioms budgetA_low_form
#print axioms budgetA_tangent
#print axioms budgetB_tangent
end
end ClarisseK2

