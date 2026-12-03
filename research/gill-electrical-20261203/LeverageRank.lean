module
public import Leverage

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {K E : Type} [Fintype K] [Fintype E] [DecidableEq K]

/-- A subspace of an edge Euclidean space with coordinate leverage at most
one half has dimension at most half the number of edges, represented here
by any orthonormal basis of that subspace. -/
theorem half_leverage_rank (T:K→E→ℝ)
    (horth:∀ i j,(∑ e,T i e*T j e)=if i=j then 1 else 0)
    (h:∀ e (c:K→ℝ),2*(∑ i,c i*T i e)^2≤∑ f,(∑ i,c i*T i f)^2) :
    2*Fintype.card K≤Fintype.card E := by
  have hnorm (c:K→ℝ):(∑ f,(∑ i,c i*T i f)^2)=∑ i,(c i)^2 := by
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    have ht (j:K) : (∑ f,c i*T i f*(c j*T j f))=(c i*c j)*(∑ f,T i f*T j f) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring
    simp_rw [ht,horth]
    simp
  have hcol (e:E):(∑ i,(T i e)^2)≤1/2 := by
    have hh:=h e (fun i=>T i e)
    rw [hnorm] at hh
    simp_rw [←pow_two] at hh
    have hn:0≤∑ i,(T i e)^2 := Finset.sum_nonneg (fun i _=>sq_nonneg _)
    nlinarith
  have hcount:(∑ e,∑ i,(T i e)^2)=(Fintype.card K:ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [pow_two,horth]
    simp
  have hs : (∑ e,∑ i,(T i e)^2)≤∑ _e:E, (1/2:ℝ) :=
    Finset.sum_le_sum (fun e _=>hcol e)
  rw [hcount] at hs
  simp at hs
  exact_mod_cast (show (2:ℝ)*(Fintype.card K:ℝ)≤(Fintype.card E:ℝ) by linarith)

#print axioms half_leverage_rank
end
end GillBell
