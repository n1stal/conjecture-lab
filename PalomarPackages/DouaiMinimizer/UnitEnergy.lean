module
public import UnitProduct
@[expose] public section
namespace DouaiSharp
open Finset
def ridgeWeight {d:ℕ}(b:ℕ→ℝ)(u:ℕ→Fin d→ℤ)(i j:ℕ):ℝ:=
  if i=j then 0 else b i*b j*((latticeLength (u i) (u j):ℝ)^2-1)
def ridgeEnergy {d:ℕ}(k:ℕ)(b:ℕ→ℝ)(u:ℕ→Fin d→ℤ):ℝ:=
  ∑ i∈range k,∑ j∈range k,if i=j then 0 else b i*b j*(latticeLength (u i) (u j):ℝ)^2
theorem energy_decomp {d:ℕ}(k:ℕ)(b:ℕ→ℝ)(u:ℕ→Fin d→ℤ)(hm:pref b k=1):
    ridgeEnergy k b u=1-pref (fun i=>(b i)^2) k + ∑i∈range k,∑j∈range k,ridgeWeight b u i j:=by
  classical
  have one (i:ℕ)(hi:i∈range k):
      (∑j∈range k,if i=j then 0 else b i*b j*(latticeLength (u i) (u j):ℝ)^2)=
       b i-(b i)^2+∑j∈range k,ridgeWeight b u i j:=by
    have hh (j:ℕ): (if i=j then 0 else b i*b j*(latticeLength (u i) (u j):ℝ)^2)=
        b i*b j-(if j=i then (b i)^2 else 0)+ridgeWeight b u i j:=by
      by_cases h:i=j
      · subst j;simp [ridgeWeight];ring
      · simp [ridgeWeight,h,Ne.symm h];ring
    simp_rw [hh]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
    change (∑j∈range k,b j)=1 at hm
    simp [hm,hi]
  unfold ridgeEnergy
  rw [sum_congr rfl one,sum_add_distrib,sum_sub_distrib]
  change (∑i∈range k,b i)=1 at hm
  rw [hm];rfl
theorem ridgeWeight_nonneg {d:ℕ}{b:ℕ→ℝ}{u:ℕ→Fin d→ℤ}{i j:ℕ}
   (hbi:0≤b i)(hbj:0≤b j)(hin:i≠j→u i≠u j):0≤ridgeWeight b u i j:=by
  by_cases ij:i=j
  · simp [ridgeWeight,ij]
  · have hh:1≤(latticeLength (u i) (u j):ℝ):=by exact_mod_cast length_pos (hin ij)
    simp only [ridgeWeight,ite_eq_right ij]
    exact mul_nonneg (mul_nonneg hbi hbj) (by nlinarith [sq_nonneg ((latticeLength (u i) (u j):ℝ)-1)])
theorem pair_contribution (k:ℕ) (f:ℕ→ℕ→ℝ) (hf:∀ i<k+2,∀ j<k+2,0≤f i j):
  f k (k+1)+f (k+1) k≤∑i∈range (k+2),∑j∈range (k+2),f i j:=by
  let row i:=∑j∈range (k+2),f i j
  have row0 (i:ℕ)(hi:i<k+2):0≤row i:=sum_nonneg (fun j hj=>hf i hi j (mem_range.mp hj))
  have hk:f k (k+1)≤row k:=single_le_sum (fun j hj=>hf k (by omega) j (mem_range.mp hj)) (mem_range.mpr (by omega))
  have hk':f (k+1) k≤row (k+1):=single_le_sum (fun j hj=>hf (k+1) (by omega) j (mem_range.mp hj)) (mem_range.mpr (by omega))
  change _ ≤ ∑i∈range (k+2),row i
  rw [sum_range_succ,sum_range_succ]
  linarith [sum_nonneg (s:=range k) (fun j hj=>row0 j (by have hh:=mem_range.mp hj;omega))]
theorem energy_unit_partition {d:ℕ}(k:ℕ)(hk:3≤k)(b:ℕ→ℝ)(u:ℕ→Fin d→ℤ)
    (ht:pref b (k+2)=1)(hb:∀j,pref (fun i=>b i*(u i j:ℝ)) (k+2)=0)
    (hp:∀ i < k+2,0<b i)(hd:∀i j,i≤j→j<k+2→b j≤b i)
    (hu:∀i<k+2,∃q:ℕ,b i=1/(q:ℝ))
    (hne:∀i<k+2,∀j<k+2,i≠j→u i≠u j):
    1-cut k≤ridgeEnergy (k+2) b u:=by
  have hnon (i:ℕ)(hi:i<k+2)(j:ℕ)(hj:j<k+2):0≤ridgeWeight b u i j:=
    ridgeWeight_nonneg (hp i hi).le (hp j hj).le (hne i hi j hj)
  have he:=energy_decomp (k+2) b u ht
  by_cases hc:pref (fun i=>(b i)^2) (k+2)≤cut k
  · linarith [sum_nonneg (s:=range (k+2)) (fun i hi=>sum_nonneg (s:=range (k+2)) (fun j hj=>hnon i (mem_range.mp hi) j (mem_range.mp hj)))]
  have prefEq:∀ i<k,b i=term i:=by
    exact sorted_unit_prefix (n:=k+1) (by omega) b (fun i hi=>hp i (by omega)) ht
      (fun i j hij hj=>hd i j hij (by omega)) (fun i hi=>hu i (by omega)) (by simpa using lt_of_not_ge hc)
  have hu':∀i∈({k,k+1}:Finset ℕ),∃q:ℕ,b i=1/(q:ℝ):=by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> apply hu <;> omega
  have prod:=greedy_tail_product k b u ht hb prefEq (hp _ (by omega)) (hp _ (by omega)) (hne k (by omega) (k+1) (by omega) (by omega)) hu'
  have p1:=pair_contribution k (ridgeWeight b u) hnon
  have symm:latticeLength (u (k+1)) (u k)=latticeLength (u k) (u (k+1)):=by
    unfold latticeLength;congr 1;funext j;rw [←Int.natAbs_neg];congr 1;ring
  simp [ridgeWeight,symm] at p1
  have hm:pref b k=pref term k:=sum_congr rfl fun i hi=>prefEq i (mem_range.mp hi)
  have hq:pref (fun i=>(b i)^2) k=pref (fun i=>(term i)^2) k:=
    sum_congr rfl fun i hi=>by dsimp only; rw [prefEq i (mem_range.mp hi)]
  rw [pref_succ,pref_succ,hq] at he
  rw [pref_succ,pref_succ,hm,term_pref] at ht
  unfold cut
  have ht2: b k+b (k+1)=1/(den k:ℝ):=by linarith
  have sq: (b k+b (k+1))^2=1/(den k:ℝ)^2:=by rw [ht2,div_pow,one_pow]
  simp only [ridgeWeight] at he
  nlinarith only [he,p1,prod,sq]
#print axioms energy_unit_partition
end DouaiSharp
