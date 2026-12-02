module
public import BasisAverage
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section
namespace BinaryMW
open Finset Classical
noncomputable section

theorem avg_sum {X I:Type*}[Fintype X][Fintype I](f:X→I→ℝ) :
    avg (fun x=>∑i,f x i)=∑i,avg (fun x=>f x i) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

theorem avg_mono {X:Type*}[Fintype X]{f g:X→ℝ}(h:∀x,f x≤g x) : avg f≤avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _=>h x)) (by positivity)

theorem avg_mul_const {X:Type*}[Fintype X](f:X→ℝ)(a:ℝ) :
    avg (fun x=>a*f x)=a*avg f := by
  unfold avg
  rw [←Finset.mul_sum,mul_div_assoc]

theorem sum_pow_card {E:Type*}[Fintype E][DecidableEq E](z:ℝ) :
    (∑ S:Finset E,z^S.card)=(1+z)^Fintype.card E := by
  have h (S:Finset E) : (∑ T∈S.powerset,z^T.card)=(1+z)^S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_powerset_insert ha,Finset.card_insert_of_notMem ha,pow_succ]
      have he: (∑ T∈S.powerset,z^(insert a T).card)=z*∑ T∈S.powerset,z^T.card:=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        rw [Finset.card_insert_of_notMem (fun hm=>ha (Finset.mem_powerset.mp hT hm)),pow_succ,mul_comm]
      rw [he,ih]
      ring
  simpa using h (univ:Finset E)

variable {n r:ℕ}

theorem avg_left_term (S:Finset (Fin n)) {t:ℝ}(ht:1≤t)(ht2:t≤2) :
    avg (fun A:Columns n r=>t^(r-rk A S))≤2*(t^r*(1/t)^S.card+1) := by
  have ht0:0<t:=by linarith
  have h := avg_deficit_subset (r:=r) S
  let c:=t^(r-min r S.card)
  have hc:0≤c:=by dsimp[c];positivity
  have hterm:∀A:Columns n r,t^(r-rk A S)≤c*2^(min r S.card-rk A S):=by
    intro A
    have hrk:=le_min (rk_le_r A S) (rk_le_card A S)
    have he:r-rk A S=(r-min r S.card)+(min r S.card-rk A S):=by omega
    rw [he,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht2 _) hc
  calc
    _ ≤ avg (fun A:Columns n r=>c*2^(min r S.card-rk A S)):=avg_mono hterm
    _ ≤ c*2 := by rw [avg_mul_const]; exact mul_le_mul_of_nonneg_left h hc
    _ ≤ _ := by
      dsimp[c]
      by_cases hs:S.card≤r
      · rw [min_eq_right hs,pow_sub₀ t (ne_of_gt ht0) hs,div_pow,one_pow]
        rw [one_div]
        linarith
      · rw [min_eq_left (by omega),Nat.sub_self,pow_zero]
        have :0≤t^r*(1/t)^S.card:=by positivity
        linarith

theorem avg_right_term (S:Finset (Fin n)) {x:ℝ}(hx:2≤x)(hx3:x≤3) :
    avg (fun A:Columns n r=>(x*x-1)^S.card/(x-1)^rk A S) ≤
      2*((x*x-1)^S.card/(x-1)^r+(x+1)^S.card) := by
  let t:=x-1
  let z:=x*x-1
  have ht:1≤t:=by dsimp[t];linarith
  have ht2:t≤2:=by dsimp[t];linarith
  have htp:0<t:=by linarith
  have hz:0≤z:=by dsimp[z];nlinarith
  let c:=z^S.card/t^(min r S.card)
  have hc:0≤c:=by dsimp[c];positivity
  have h := avg_deficit_subset (r:=r) S
  have hterm:∀A:Columns n r,z^S.card/t^rk A S≤c*2^(min r S.card-rk A S):=by
    intro A
    have hrk:=le_min (rk_le_r A S) (rk_le_card A S)
    have he:z^S.card/t^rk A S=c*t^(min r S.card-rk A S):=by
      dsimp[c]
      rw [pow_sub₀ t (ne_of_gt htp) hrk]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht2 _) hc
  change avg (fun A:Columns n r=>z^S.card/t^rk A S) ≤ 2*(z^S.card/t^r+(x+1)^S.card)
  calc
    _ ≤ avg (fun A:Columns n r=>c*2^(min r S.card-rk A S)):=avg_mono hterm
    _ ≤ c*2 := by rw [avg_mul_const]; exact mul_le_mul_of_nonneg_left h hc
    _ ≤ _ := by
      dsimp[c]
      by_cases hs:S.card≤r
      · rw [min_eq_right hs,←div_pow]
        have he:z/t=x+1:=by
          apply (div_eq_iff (ne_of_gt htp)).mpr
          dsimp[z,t];ring
        rw [he]
        have :0≤z^S.card/t^r:=by positivity
        linarith
      · rw [min_eq_left (by omega)]
        have :0≤(x+1)^S.card:=by positivity
        linarith

theorem avg_left_axis {x:ℝ}(hx:2≤x)(hx3:x≤3) :
    avg (fun A:Columns n r=>liftAxis A x)≤2*((x-1)^r*(1+1/(x-1))^n+2^n) := by
  unfold liftAxis
  rw [avg_sum]
  calc
    _ ≤ ∑ S:Finset (Fin n),2*((x-1)^r*(1/(x-1))^S.card+1) :=
      Finset.sum_le_sum (fun S _=>avg_left_term S (by linarith) (by linarith))
    _ = _ := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,sum_pow_card]
      simp

theorem avg_right_axis {x:ℝ}(hx:2≤x)(hx3:x≤3) :
    avg (fun A:Columns n r=>rightAxis A x)≤2*((x*x)^n/(x-1)^r+(x+2)^n) := by
  unfold rightAxis
  rw [avg_sum]
  calc
    _ ≤ ∑ S:Finset (Fin n),2*((x*x-1)^S.card/(x-1)^r+(x+1)^S.card) :=
      Finset.sum_le_sum (fun S _=>avg_right_term S hx hx3)
    _ = _ := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_div,sum_pow_card,sum_pow_card]
      simp only [Fintype.card_fin]
      ring
#print axioms avg_left_axis
#print axioms avg_right_axis
end
end BinaryMW
