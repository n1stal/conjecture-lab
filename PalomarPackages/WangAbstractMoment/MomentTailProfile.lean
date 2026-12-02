module
public import MomentSignPolynomial

@[expose] public section
open Polynomial Set MeasureTheory Filter Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I]

/-- The finite step data associated with the distinct positive magnitude
locations of the source optimizer. Zero entries make no jumps. -/
structure TailProfile (v:I→ℝ) (k:ℕ) where
  a:ℝ
  y:ℕ→ℝ
  level:ℕ→ℤ
  ha:0<a
  hy0:∀i<k,0<y i
  hya:∀i<k,y i<a^2
  hsorted:∀ i j, i<j → j<k → y i<y j
  hv:∀i,|v i|≤a
  htop:level k=1
  hvalue:∀ (t:ℝ),0<t → t<a → ∀j≤k,
    (∀i<j,y i<t^2) → (∀ i, j ≤ i → i < k → t^2 < y i) →
      signedTail v t=(level j:ℝ)

theorem ordered_level (y:ℕ→ℝ)(k:ℕ)(hs:∀ i j,i < j → j < k → y i < y j)
    (x:ℝ)(hx:∀i<k,x≠y i):
    ∃j≤k,(∀i<j,y i<x)∧(∀ i,j ≤ i → i < k → x < y i):=by
  by_cases h:∃i<k,x<y i
  · let j:=Nat.find h
    have hj:=Nat.find_spec h
    refine ⟨j,hj.1.le,?_,?_⟩
    · intro i hi
      have hn:=Nat.find_min h hi
      have hiK:i<k:=hi.trans hj.1
      have hnot : ¬x<y i:=fun h=>hn ⟨hiK,h⟩
      exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (hx i hiK))
    · intro i hi hik
      by_cases he:i=j
      · simpa [he] using hj.2
      · exact hj.2.trans (hs j i (by omega) hik)
  · refine ⟨k,le_rfl,?_,?_⟩
    · intro i hi
      have hb:¬x<y i:=fun hl=>h ⟨i,hi,hl⟩
      exact lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm (hx i hi))
    · omega

theorem tail_outside (v:I→ℝ)(a t:ℝ)(hv:∀i,|v i|≤a)
    (h: t≤0∨a<t): signedTail v t=0:=by
  unfold signedTail
  apply Finset.sum_eq_zero
  intro i hi
  have hn:t∉Set.Ioc 0 |v i|:=by
    intro ht
    rcases h with h|h
    · linarith [ht.1]
    · linarith [ht.2,hv i]
  rw [indicator_of_notMem hn]

theorem profile_generic_sign_ae (v:I→ℝ)(k:ℕ)(P:TailProfile v k)
    (s:ℕ→ℝ)(hs:∀i,s i=1∨s i= -1)(htop:s k=1)
    (hsgn:∀j≤k,0≤s j*(P.level j:ℝ)):
    ∀ᵐ t ∂volume,0≤polyTail v (changePoly P.y s k) t :=by
  have ht:∀ᵐ t:ℝ ∂volume,t≠P.a:=volume.ae_ne P.a
  have hroot:∀ᵐ t:ℝ ∂volume,∀ i:Fin k,t≠Real.sqrt (P.y i):=
    ae_all_iff.mpr (fun i=>volume.ae_ne (Real.sqrt (P.y i)))
  filter_upwards [ht,hroot] with t hta hty
  by_cases h0:0<t
  · by_cases hA:t<P.a
    · have hne:∀i<k,t^2≠P.y i:=by
        intro i hi h
        have hh:=hty ⟨i,hi⟩
        apply hh
        change t=Real.sqrt (P.y i)
        rw [←h,Real.sqrt_sq h0.le]
      obtain ⟨j,hj,hl,hr⟩:=ordered_level P.y k P.hsorted (t^2) hne
      have htail:=P.hvalue t h0 hA j hj hl hr
      have hpoly:=changePoly_sign P.y s hs k j hj (t^2) hl hr
      rw [htop,mul_one] at hpoly
      unfold polyTail
      rw [htail]
      have h:=mul_nonneg hpoly.le (hsgn j hj)
      have hsq:(s j)^2=1:=by rcases hs j with he|he <;> simp[he]
      have he : (changePoly P.y s k).eval (t^2)*(P.level j:ℝ)≥0:=by
        nlinarith only [h,congrArg (fun x:ℝ=>x*((changePoly P.y s k).eval (t^2)*(P.level j:ℝ))) hsq]
      nlinarith [mul_nonneg (sq_nonneg t) he]
    · rw [polyTail,tail_outside v P.a t P.hv (Or.inr (lt_of_le_of_ne (le_of_not_gt hA) (Ne.symm hta)))]
      simp
  · rw [polyTail,tail_outside v P.a t P.hv (Or.inl (le_of_not_gt h0))]
    simp

theorem profile_no_omitted_boundary (v:I→ℝ)(k:ℕ)(P:TailProfile v k)(hk:1≤k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0)
    (s:ℕ→ℝ)(hs:∀i,s i=1∨s i= -1)(htop:s k=1)
    (hsgn:∀j≤k,0≤s j*(P.level j:ℝ)):
    ∀i<k,s i≠s (i+1):=by
  intro i hi he
  let q:=changePoly P.y s k
  have hd:q.natDegree<k:=changePoly_degree_lt P.y s k i hi he
  have hzero:=polyTail_integral_zero v q k hd hm
  have hnon:=profile_generic_sign_ae v k P s hs htop hsgn
  have hpositive:0<∫t,polyTail v q t:=by
    apply (integral_pos_iff_support_of_nonneg_ae hnon (polyTail_integrable v q)).2
    have hyk:Real.sqrt (P.y (k-1))<P.a:=by
      rw [←Real.sqrt_sq P.ha.le]
      exact Real.sqrt_lt_sqrt (P.hy0 (k-1) (by omega)).le (P.hya (k-1) (by omega))
    have h0:0≤Real.sqrt (P.y (k-1)):=Real.sqrt_nonneg _
    have hsub:Set.Ioo (Real.sqrt (P.y (k-1))) P.a ⊆ Function.support (polyTail v q):=by
      intro t ht
      have ht0:0<t:=h0.trans_lt ht.1
      have hy:∀i<k,P.y i<t^2:=by
        intro i hik
        have ht2:P.y (k-1)<t^2:=by
          rw [←Real.sq_sqrt (P.hy0 (k-1) (by omega)).le]
          nlinarith [mul_pos (sub_pos.mpr ht.1) (show 0<t+Real.sqrt (P.y (k-1)) by linarith)]
        by_cases he:i=k-1
        · simpa [he] using ht2
        · exact (P.hsorted i (k-1) (by omega) (by omega)).trans ht2
      have htail:=P.hvalue t ht0 ht.2 k le_rfl hy (by omega)
      rw [P.htop,Int.cast_one] at htail
      have hpoly:=changePoly_sign P.y s hs k k le_rfl (t^2) hy (by omega)
      rw [htop,mul_one,mul_one] at hpoly
      unfold Function.support
      simp only [Set.mem_ofPred_eq,polyTail,q,htail,mul_one]
      exact (mul_pos hpoly (sq_pos_of_pos ht0)).ne'
    have hpos:0<volume (Set.Ioo (Real.sqrt (P.y (k-1))) P.a):=by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hyk)
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  linarith

#print axioms profile_no_omitted_boundary
end WangMomentSharp
