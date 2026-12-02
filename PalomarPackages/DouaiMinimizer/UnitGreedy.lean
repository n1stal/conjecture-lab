module
public import UnitTail
@[expose] public section
namespace DouaiSharp
open Finset
theorem sorted_unit_prefix {n:ℕ}(hn:4≤n)(b:ℕ→ℝ)
  (hb:∀i≤n,0<b i)(hs:pref b (n+1)=1)(hd:∀i j,i≤j→j≤n→b j≤b i)
  (hu:∀i≤n,∃q:ℕ,b i=1/(q:ℝ))
  (hbad:cut (n-1)<pref (fun i=>(b i)^2) (n+1)):
  ∀i<n-1,b i=term i:=by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hpre:∀ j < i,b j=term j:=fun j hj=>ih j hj (by omega)
    let A:=range (n+1) \ range i
    have hsub:range i ⊆ range (n+1):=range_mono (by omega)
    have hA (j:ℕ): j∈A ↔ i≤j ∧ j≤n:=by dsimp [A]; simp;omega
    have hia:i∈A:=(hA _).mpr ⟨le_rfl,by omega⟩
    have has:∑j∈A,b j=1/(den i:ℝ):=by
      have hh:=sum_sdiff hsub (f:=b)
      have hp:∑ j∈range i,b j=pref term i:=by exact sum_congr rfl fun j hj=>hpre j (mem_range.mp hj)
      change (∑j∈range (n+1),b j)=1 at hs
      rw [hp,term_pref,hs] at hh
      dsimp [A];linarith
    have haq:pref (fun j=>(b j)^2) (n+1)=pref (fun j=>(term j)^2) i+∑j∈A,(b j)^2:=by
      have hh:=sum_sdiff hsub (f:=fun j=>(b j)^2)
      have hp:∑ j∈range i,(b j)^2=pref (fun j=>(term j)^2) i:=by
        exact sum_congr rfl fun j hj=>by rw [hpre j (mem_range.mp hj)]
      rw [hp] at hh; dsimp [pref,A] at *;linarith
    have ha0:∀j∈A,0≤b j:=fun j hj=>(hb _ ((hA _).mp hj).2).le
    have hmax:∀j∈A,b j≤b i:=fun j hj=>hd i j ((hA _).mp hj).1 ((hA _).mp hj).2
    have htail:b i<1/(den i:ℝ):=by
      have hh:=sum_erase_add A b hia
      have hnext:i+1∈A.erase i:=mem_erase.mpr ⟨by omega,(hA _).mpr ⟨by omega,by omega⟩⟩
      have hh1:=single_le_sum (f:=b) (fun j hj=>ha0 j (mem_of_mem_erase hj)) hnext
      rw [has] at hh
      linarith [hb (i+1) (by omega)]
    obtain ⟨q,hq⟩:=hu i (by omega)
    have hqp:q≠0:=by rintro rfl; simpa [hq] using hb i (by omega)
    have hqr:0<(q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hqp
    have hKi:0<(den i:ℝ):=by exact_mod_cast den_pos i
    rw [hq] at htail
    have hqgt:den i<q:=by
      by_contra! hle
      have hx:(q:ℝ)≤den i:=by exact_mod_cast hle
      linarith [one_div_le_one_div_of_le hqr hx]
    by_cases he:q=den i+1
    · simp [hq,he,term]
    have hnat:den i+2 ≤ q:=by omega
    have hx:(den i:ℝ)+2≤q:=by exact_mod_cast hnat
    have hcap:b i≤1/((den i:ℝ)+2):=by rw [hq];exact one_div_le_one_div_of_le (by positivity) hx
    by_cases hsmall:i≤1
    · have hsmallcap:∑j∈A,(b j)^2 ≤ (1/(den i:ℝ))*(1/((den i:ℝ)+2)) := by
        rw [←has, sum_mul]
        apply sum_le_sum;intro j hj;rw [pow_two]
        exact mul_le_mul_of_nonneg_left ((hmax j hj).trans hcap) (ha0 _ hj)
      have hcut:=cut_mono (show 3≤n-1 by omega)
      exfalso
      rw [haq] at hbad
      interval_cases i <;> norm_num [cut,pref,term,den,sum_range_succ] at hcut hsmallcap hbad ⊢ <;> linarith
    have hk:4≤(den i:ℝ):=by
      have h6:6≤den i:=den_mono (show 2 ≤ i by omega)
      exact_mod_cast (show 4≤den i by omega)
    have half:1/(den i:ℝ)≤2*(1/((den i:ℝ)+2)):=by
      have h2:0<(den i:ℝ)+2:=by positivity
      field_simp;linarith
    have htailSq:=(sqsum_le_cap A b i hia (1/(den i:ℝ)) (1/((den i:ℝ)+2)) ha0 has hmax hcap half).trans (two_square_unit_gap _ hk)
    have hcle:=cut_mono (show i+1≤n-1 by omega)
    have heq:cut (i+1)=pref (fun j=>(term j)^2) i + ((1/((den i:ℝ)+1))^2-1/((den i:ℝ)*((den i:ℝ)+1))^2):=by
      simp only [cut,pref_succ,term,den,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    rw [heq] at hcle
    rw [haq] at hbad
    linarith
#print axioms sorted_unit_prefix
end DouaiSharp
