module
public import MonotoneCut
@[expose] public section
namespace DouaiSharp
open Finset
theorem sqsum_le_mass_sq {α:Type*} (A:Finset α)(b:α→ℝ)(h:∀j∈A,0≤b j):
 (∑j∈A,(b j)^2)≤(∑j∈A,b j)^2:=by
  calc
    _ ≤ ∑ j∈A, b j*(∑i∈A,b i) := by
      apply sum_le_sum; intro j hj
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (single_le_sum h hj) (h j hj)
    _ = _ := by rw [←sum_mul,pow_two]
theorem sqsum_le_cap {α:Type*} [DecidableEq α] (A:Finset α)(b:α→ℝ)
    (j:α)(hj:j∈A)(S B:ℝ)(hn:∀i∈A,0≤b i)(hs:∑i∈A,b i=S)
    (hm:∀i∈A,b i≤b j)(hcap:b j≤B)(_hhalf:S≤2*B):
    (∑i∈A,(b i)^2) ≤ B^2+(S-B)^2:=by
  by_cases hjS:2*b j≤S
  · have hnS:0≤S:=hs ▸ sum_nonneg hn
    have hC : ∑i∈A,(b i)^2 ≤ S*(b j) := by
      rw [←hs,sum_mul]
      apply sum_le_sum; intro i hi; rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hm i hi) (hn i hi)
    nlinarith [mul_nonneg hnS (show 0≤S-2*b j by linarith),sq_nonneg (2*B-S)]
  · have hn':∀i∈A.erase j,0≤b i:=fun i hi=>hn i (mem_of_mem_erase hi)
    have h1:=sqsum_le_mass_sq (A.erase j) b hn'
    have h2:∑ i∈A.erase j,b i=S-b j:=by
      have hh:=sum_erase_add A b hj; linarith
    rw [h2] at h1
    have h3:=sum_erase_add A (fun i=>(b i)^2) hj
    nlinarith [mul_nonneg (sub_nonneg.mpr hcap) (show 0≤B+b j-S by linarith)]
theorem two_square_unit_gap (K:ℝ)(h:4≤K):
 (1/(K+2))^2 + (1/K-1/(K+2))^2 ≤
 (1/(K+1))^2 - 1/(K*(K+1))^2 := by
  have K0:0<K:=by linarith
  have K1:0<K+1:=by linarith
  have K2:0<K+2:=by linarith
  field_simp
  nlinarith only [mul_nonneg (show 0≤K+1 by linarith) (show 0≤2*K^2-4*K-8 by nlinarith [sq_nonneg (K-4)])]
#print axioms sqsum_le_cap
#print axioms two_square_unit_gap
end DouaiSharp
