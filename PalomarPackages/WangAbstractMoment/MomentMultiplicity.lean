module
public import MomentPairCancellation
@[expose] public section
open Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I] [DecidableEq I]
theorem multiplicity_bound (y m:I→ℝ)(a Q:ℝ)(e:I)
    (hy:Function.Injective y)(he:y e=1)(hy0:∀i,0≤y i)(hy1:∀i,y i≤1)
    (hm:∀i,0≤m i)(ha:1≤a)(ha2:a≤2)(hQ:Q=a^2+∑i,m i*y i)
    (h:∀i≠e, m i*(a^2-y i)*(1-y i)/2+
      (∑j,pairTerm y (fun l=>m l*y l*(a^2-y l)) i j) ≤ Q*(a+1)/2):
    1+∑i,m i ≤ 1+46*(Fintype.card I:ℝ)*Q:=by
  have hs:=weighted_split_sum y m a Q e hy he h
  have hA:∀i,0≤a^2-y i:=fun i=>by nlinarith [hy1 i,ha]
  have hp(i:I):m i≤4*(m i*(a^2-y i)*(1-y i))+2*m i*y i:=by
    by_cases hhalf:y i≤1/2
    · have hd:1/4≤(a^2-y i)*(1-y i):=by
        have h0:1/2≤a^2-y i:=by nlinarith
        have h1:1/2≤1-y i:=by linarith
        nlinarith [mul_le_mul h0 h1 (by norm_num : (0:ℝ)≤1/2) (hA i)]
      have ho:=mul_le_mul_of_nonneg_left hd (hm i)
      nlinarith [mul_nonneg (hm i) (hy0 i)]
    · have ho:=mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤y i by linarith) (hm i)
      nlinarith [mul_nonneg (mul_nonneg (hm i) (hA i)) (sub_nonneg.mpr (hy1 i))]
  have hsum:∑i,m i≤4*(∑i,m i*(a^2-y i)*(1-y i))+2*(∑i,m i*y i):=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _=>by nlinarith only [hp i]
  have hsy:∑i,m i*y i≤Q:=by rw [hQ];nlinarith
  have hsy0:0≤∑i,m i*y i:=Finset.sum_nonneg fun i _=>mul_nonneg (hm i) (hy0 i)
  have hQ0:0≤Q:=by rw [hQ];positivity
  have hA4:∑i,m i*y i*(a^2-y i)≤4*Q:=by
    calc
      _≤∑i,4*(m i*y i):=Finset.sum_le_sum fun i _=>by
        have hi:a^2-y i≤4:=by nlinarith [hy0 i,ha2,ha]
        have H:=mul_le_mul_of_nonneg_left hi (mul_nonneg (hm i) (hy0 i))
        linarith
      _≤4*Q:=by rw [←Finset.mul_sum];linarith
  have cardpos:(1:ℝ)≤Fintype.card I:=by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hc:0≤(Fintype.card I:ℝ)-1:=by linarith
  have hB:Q*(a+1)+2*∑i,m i*y i*(a^2-y i)≤11*Q:=by
    nlinarith [mul_le_mul_of_nonneg_left (show a+1≤3 by linarith) hQ0]
  have hcB:=mul_le_mul_of_nonneg_left hB hc
  have hsB:∑i,m i*(a^2-y i)*(1-y i)≤11*((Fintype.card I:ℝ)-1)*Q:=by nlinarith [hs.trans hcB]
  have hQcard:=mul_nonneg (sub_nonneg.mpr cardpos) hQ0
  nlinarith [hsum,hsy,hsB,hQ0,hQcard]
#print axioms multiplicity_bound
end WangMomentSharp
