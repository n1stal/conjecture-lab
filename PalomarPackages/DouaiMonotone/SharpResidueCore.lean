module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace DouaiSharp
open Finset
variable {I C:Type*} [DecidableEq C]
set_option linter.unusedSectionVars false

noncomputable def residual (A:Finset I) (b:I→ℝ) : ℝ :=
 if h:A.Nonempty then max 0 (2*(A.sup' h b)-∑i∈A,b i) else 0

noncomputable def penalty (A:Finset I) (c:I→C) (b:I→ℝ) : ℝ :=
 ∑ r∈A.image c,(residual (A.filter (c · = r)) b)^2

theorem residual_nonneg (A:Finset I) (b:I→ℝ) : 0≤residual A b := by
 unfold residual
 split
 · exact le_max_left _ _
 · exact le_rfl

theorem lower_residual {A:Finset I} (b:I→ℝ) {i:I} (hi:i∈A) :
 2*b i-∑ j∈A,b j≤residual A b := by
 rw [residual,dite_eq_left ⟨i,hi⟩]
 exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (Finset.le_sup' b hi) (by norm_num)) _).trans (le_max_right _ _)

theorem residual_congr {A:Finset I} {b b':I→ℝ} (h:∀i∈A,b i=b' i) :
 residual A b=residual A b' := by
 by_cases hA:A.Nonempty
 · rw [residual,dite_eq_left hA,residual,dite_eq_left hA,Finset.sup'_congr hA rfl h,Finset.sum_congr rfl h]
 · simp [residual,hA]

theorem penalty_congr {A:Finset I} (c:I→C) {b b':I→ℝ} (h:∀i∈A,b i=b' i) :
 penalty A c b=penalty A c b' := by
 unfold penalty
 apply sum_congr rfl
 intro r hr
 rw [residual_congr (fun i hi=>h i (mem_filter.mp hi).1)]

theorem residual_sq_le (A:Finset I) (b:I→ℝ) (hb:∀i∈A,0≤b i) :
 (residual A b)^2≤∑ i∈A,(b i)^2 := by
 by_cases hA:A.Nonempty
 · obtain ⟨m,hm,hmax⟩:=exists_mem_eq_sup' hA b
   have hR:residual A b≤b m := by
     rw [residual,dite_eq_left hA,hmax]
     apply max_le (hb m hm)
     linarith [Finset.single_le_sum hb hm]
   have h := (sq_le_sq₀ (residual_nonneg A b) (hb m hm)).mpr hR
   exact h.trans (Finset.single_le_sum (fun i _=>sq_nonneg (b i)) hm)
 · simp [residual,Finset.not_nonempty_iff_eq_empty.mp hA]

theorem penalty_le (A:Finset I) (c:I→C) {b:I→ℝ} (hb:∀i∈A,0≤b i) :
 penalty A c b≤∑ i∈A,(b i)^2 := by
 unfold penalty
 rw [←Finset.sum_fiberwise_of_maps_to (s:=A) (t:=A.image c) (g:=c) (fun i hi=>mem_image_of_mem c hi) (fun i=>(b i)^2)]
 exact sum_le_sum (fun r _=>residual_sq_le _ _ (fun i hi=>hb i (mem_filter.mp hi).1))

private theorem sum_pair_le {A:Finset I} (f:I→ℝ) (hf:∀i∈A,0≤f i)
 {i j:I} (hi:i∈A) (hj:j∈A) (hne:i≠j) :
 f i+f j≤∑ k∈A,f k := by
 classical
 have hsub:({i,j}:Finset I)⊆A:=insert_subset hi (singleton_subset_iff.mpr hj)
 calc
   _=∑ k∈({i,j}:Finset I),f k := by simp [hne]
   _≤_:=sum_le_sum_of_subset_of_nonneg hsub (fun k hk _=>hf k hk)

theorem residual_pair_bound {A:Finset I} (b:I→ℝ) (hb:∀i∈A,0≤b i)
 {i j:I} (hi:i∈A) (hj:j∈A) (hne:i≠j) :
 (residual A b)^2+2*b i*b j≤∑ k∈A,(b k)^2 := by
 classical
 let hA:A.Nonempty:=⟨i,hi⟩
 obtain ⟨m,hm,hmax⟩:=exists_mem_eq_sup' hA b
 by_cases hmi:m=i
 · subst m
   have hji:b j≤b i := by rw [←hmax]; exact Finset.le_sup' b hj
   have hR:residual A b≤b i-b j := by
     rw [residual,dite_eq_left hA,hmax]
     apply max_le (sub_nonneg.mpr hji)
     linarith [sum_pair_le b hb hi hj hne]
   have hsq: (residual A b)^2≤(b i-b j)^2 :=
     (sq_le_sq₀ (residual_nonneg A b) (sub_nonneg.mpr hji)).mpr hR
   have hpair:=sum_pair_le (fun k=>(b k)^2) (fun k _=>sq_nonneg _) hi hj hne
   nlinarith
 by_cases hmj:m=j
 · subst m
   have hij:b i≤b j := by rw [←hmax]; exact Finset.le_sup' b hi
   have hR:residual A b≤b j-b i := by
     rw [residual,dite_eq_left hA,hmax]
     apply max_le (sub_nonneg.mpr hij)
     linarith [sum_pair_le b hb hi hj hne]
   have hsq:(residual A b)^2≤(b j-b i)^2 :=
     (sq_le_sq₀ (residual_nonneg A b) (sub_nonneg.mpr hij)).mpr hR
   have hpair:=sum_pair_le (fun k=>(b k)^2) (fun k _=>sq_nonneg _) hi hj hne
   nlinarith
 · have hR:residual A b≤b m := by
     rw [residual,dite_eq_left hA,hmax]
     apply max_le (hb m hm)
     linarith [Finset.single_le_sum hb hm]
   have hsq:(residual A b)^2≤(b m)^2 :=
     (sq_le_sq₀ (residual_nonneg A b) (hb m hm)).mpr hR
   have hsub:({m,i,j}:Finset I)⊆A:=insert_subset hm (insert_subset hi (singleton_subset_iff.mpr hj))
   have htriple := sum_le_sum_of_subset_of_nonneg (f:=fun k=>(b k)^2) hsub (fun k _ _=>sq_nonneg _)
   simp [hmi,hmj,hne] at htriple
   nlinarith [sq_nonneg (b i-b j)]

theorem penalty_pair {A:Finset I} (c:I→C) (b:I→ℝ) (hb:∀i∈A,0≤b i)
 {i j:I} (hi:i∈A) (hj:j∈A) (hne:i≠j) (he:c i=c j) :
 penalty A c b≤∑ k∈A,(b k)^2 - 2*b i*b j := by
 let R:=A.image c
 let F:=fun r=>A.filter (c · = r)
 have hrci:c i∈R:=mem_image_of_mem c hi
 have hbound : ∑ r∈R,((residual (F r) b)^2+(if r=c i then 2*b i*b j else 0))
   ≤∑ r∈R,∑ k∈F r,(b k)^2 := by
   apply sum_le_sum
   intro r hr
   have hbF:∀k∈F r,0≤b k:=fun k hk=>hb k (mem_filter.mp hk).1
   by_cases h:r=c i
   · subst r
     simp only [ite_true]
     exact residual_pair_bound b hbF (mem_filter.mpr ⟨hi,rfl⟩)
       (mem_filter.mpr ⟨hj,he.symm⟩) hne
   · simp only [h,ite_false,add_zero]
     exact residual_sq_le _ _ hbF
 rw [sum_add_distrib] at hbound
 have hite : ∑ r∈R,(if r=c i then 2*b i*b j else 0) = 2*b i*b j := by
   rw [Finset.sum_eq_single (c i)]
   · simp
   · intro r hr hne; simp [hne]
   · exact fun h=>False.elim (h hrci)
 rw [hite,Finset.sum_fiberwise_of_maps_to (s:=A) (t:=R) (g:=c)
    (fun k hk=>mem_image_of_mem c hk) (fun k=>(b k)^2)] at hbound
 unfold penalty
 linarith


theorem residual_mixture {T:Type*} (A:Finset I) (U:Finset T) (a:T→ℝ) (b:T→I→ℝ)
 (ha:∀t∈U,0≤a t) :
 residual A (fun i=>∑ t∈U,a t*b t i)≤∑ t∈U,a t*residual A (b t) := by
 have hnonneg : 0≤∑ t∈U,a t*residual A (b t) :=
   Finset.sum_nonneg (fun t ht=>mul_nonneg (ha t ht) (residual_nonneg A (b t)))
 by_cases hA:A.Nonempty
 · obtain ⟨m,hm,hmax⟩:=exists_mem_eq_sup' hA (fun i=>∑ t∈U,a t*b t i)
   rw [residual,dite_eq_left hA,hmax]
   apply max_le hnonneg
   have hsum : ∑ t∈U,a t*(2*b t m-∑ i∈A,b t i)
       = 2*(∑ t∈U,a t*b t m)-∑ i∈A,∑ t∈U,a t*b t i := by
     simp_rw [mul_sub,Finset.sum_sub_distrib]
     have h1 : ∑ t∈U,a t*(2*b t m)=2*(∑ t∈U,a t*b t m) := by
       rw [Finset.mul_sum]
       apply sum_congr rfl
       intro t ht; ring
     have h2 : ∑ t∈U,a t*(∑ i∈A,b t i)=∑ i∈A,∑ t∈U,a t*b t i := by
       simp_rw [Finset.mul_sum]
       rw [Finset.sum_comm]
     rw [h1,h2]
   rw [←hsum]
   exact sum_le_sum (fun t ht=>mul_le_mul_of_nonneg_left (lower_residual (b t) hm) (ha t ht))
 · simp [residual,hA]

theorem weighted_square {T:Type*} (U:Finset T) (a x:T→ℝ)
 (ha:∀t∈U,0≤a t) (hs:∑t∈U,a t=1) :
 (∑t∈U,a t*x t)^2≤∑t∈U,a t*(x t)^2 := by
 let m:=∑t∈U,a t*x t
 have h : 0≤∑ t∈U,a t*(x t-m)^2 :=
   sum_nonneg (fun t ht=>mul_nonneg (ha t ht) (sq_nonneg _))
 have he : ∑ t∈U,a t*(x t-m)^2 =
     (∑ t∈U,a t*(x t)^2)-2*m*(∑t∈U,a t*x t)+m^2*(∑t∈U,a t) := by
   calc
     _ = ∑ t∈U,(a t*(x t)^2-(2*m)*(a t*x t)+m^2*a t) := by
       apply sum_congr rfl
       intro t ht
       ring
     _ = _ := by
       rw [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
 rw [he,hs] at h
 change 0≤(∑t∈U,a t*(x t)^2)-2*m*m+m^2*1 at h
 change m^2≤_
 nlinarith

theorem residual_sq_mixture {T:Type*} (A:Finset I) (U:Finset T) (a:T→ℝ) (b:T→I→ℝ)
 (ha:∀t∈U,0≤a t) (hs:∑t∈U,a t=1) :
 (residual A (fun i=>∑ t∈U,a t*b t i))^2≤∑ t∈U,a t*(residual A (b t))^2 := by
 have h0:0≤∑t∈U,a t*residual A (b t) :=
   sum_nonneg (fun t ht=>mul_nonneg (ha t ht) (residual_nonneg A (b t)))
 exact ((sq_le_sq₀ (residual_nonneg _ _) h0).mpr (residual_mixture A U a b ha)).trans
   (weighted_square U a (fun t=>residual A (b t)) ha hs)

theorem penalty_mixture {T:Type*} (A:Finset I) (c:I→C) (U:Finset T) (a:T→ℝ) (b:T→I→ℝ)
 (ha:∀t∈U,0≤a t) (hs:∑t∈U,a t=1) :
 penalty A c (fun i=>∑t∈U,a t*b t i)≤∑t∈U,a t*penalty A c (b t) := by
 unfold penalty
 calc
   _≤∑r∈A.image c,∑t∈U,a t*(residual (A.filter (c ·=r)) (b t))^2 :=
     sum_le_sum (fun r _=>residual_sq_mixture _ U a b ha hs)
   _=_ := by
     rw [Finset.sum_comm]
     simp_rw [Finset.mul_sum]

end DouaiSharp
#print axioms DouaiSharp.penalty_pair
#print axioms DouaiSharp.penalty_mixture

