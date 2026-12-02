module
public import MomentTailProfile

@[expose] public section
open Polynomial Set MeasureTheory Filter Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I]

noncomputable def levelSign (c:ℕ→ℤ)(j:ℕ):ℝ := tailSign (c j:ℝ)

theorem levelSign_cases (c:ℕ→ℤ)(j:ℕ):levelSign c j=1∨levelSign c j= -1:=by
  unfold levelSign tailSign
  split <;> simp

theorem levelSign_nonnegative (c:ℕ→ℤ)(j:ℕ):0≤levelSign c j*(c j:ℝ):=by
  unfold levelSign tailSign
  split <;> simp_all; linarith

theorem profile_nonzero (v:I→ℝ)(k:ℕ)(P:TailProfile v k)(hk:1≤k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0):
    ∀j≤k,P.level j≠0:=by
  intro j hj hz
  have hjk:j<k:=by
    by_contra h
    have he:j=k:=by omega
    rw [he,P.htop] at hz
    omega
  let s:ℕ→ℝ:=fun i=>if i=j then levelSign P.level (j+1) else levelSign P.level i
  have hs(i:ℕ):s i=1∨s i= -1:=by
    dsimp[s]
    split <;> apply levelSign_cases
  have htop:s k=1:=by
    dsimp[s]
    rw [ite_eq_right (by omega : k≠j)]
    simp[levelSign,tailSign,P.htop]
  have hsgn(i:ℕ)(_hi:i≤k):0≤s i*(P.level i:ℝ):=by
    dsimp[s]
    split
    · rename_i h;subst i;simp[hz]
    · exact levelSign_nonnegative P.level i
  have hne:=profile_no_omitted_boundary v k P hk hm s hs htop hsgn j hjk
  apply hne
  simp[s]

theorem profile_alternating (v:I→ℝ)(k:ℕ)(P:TailProfile v k)(hk:1≤k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0):
    (∀j≤k,P.level j≠0)∧(∀i<k,P.level i*P.level (i+1)<0):=by
  have hn:=profile_nonzero v k P hk hm
  have htop:levelSign P.level k=1:=by simp[levelSign,tailSign,P.htop]
  have hne:=profile_no_omitted_boundary v k P hk hm (levelSign P.level)
    (levelSign_cases P.level) htop (fun i _=>levelSign_nonnegative P.level i)
  refine ⟨hn,?_⟩
  intro i hi
  have hd:=hne i hi
  unfold levelSign tailSign at hd
  by_cases h0:0≤P.level i <;> by_cases h1:0≤P.level (i+1)
  · simp [h0,h1] at hd
  · have hpos:0<P.level i:=lt_of_le_of_ne h0 (Ne.symm (hn i hi.le))
    exact mul_neg_of_pos_of_neg hpos (lt_of_not_ge h1)
  · have hpos:0<P.level (i+1):=lt_of_le_of_ne h1 (Ne.symm (hn (i+1) (by omega)))
    exact mul_neg_of_neg_of_pos (lt_of_not_ge h0) hpos
  · simp [h0,h1] at hd

theorem profile_sign_aligned (v:I→ℝ)(k:ℕ)(P:TailProfile v k)(hk:1≤k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0):
    ∀ᵐ t ∂volume,0≤polyTail v (rootPoly k (fun i=>P.y i)) t:=by
  have htop:levelSign P.level k=1:=by simp[levelSign,tailSign,P.htop]
  have hne:=profile_no_omitted_boundary v k P hk hm (levelSign P.level)
    (levelSign_cases P.level) htop (fun i _=>levelSign_nonnegative P.level i)
  have h:=profile_generic_sign_ae v k P (levelSign P.level) (levelSign_cases P.level) htop
    (fun i _=>levelSign_nonnegative P.level i)
  have he:changePoly P.y (levelSign P.level) k = rootPoly k (fun i=>P.y i):=by
    rw [changePoly,rootPoly]
    have hh:(∏ i∈range k, signFactor P.y (levelSign P.level) i)=
        ∏ i∈range k, (X-C (P.y i)):=by
      apply Finset.prod_congr rfl
      intro i hi
      rw [signFactor,ite_eq_right (hne i (mem_range.mp hi))]
    rw [hh,Finset.prod_range]
  rwa [he] at h

theorem profile_tail_abs_lower (v:I→ℝ)(k:ℕ)(P:TailProfile v k)(hk:1≤k)
    (hm:∀ j,1≤j→j≤k→∑ i,(v i)^(2*j+1)=0):
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 P.a)),1≤|signedTail v t|:=by
  have hn:=profile_nonzero v k P hk hm
  have ht:∀ᵐ t:ℝ ∂volume,t≠P.a:=volume.ae_ne P.a
  have h0:∀ᵐ t:ℝ ∂volume,t≠0:=volume.ae_ne 0
  have hroot:∀ᵐ t:ℝ ∂volume,∀ i:Fin k,t≠Real.sqrt (P.y i):=
    ae_all_iff.mpr (fun i=>volume.ae_ne (Real.sqrt (P.y i)))
  filter_upwards [ae_mono Measure.restrict_le_self ht,ae_mono Measure.restrict_le_self h0,
    ae_mono Measure.restrict_le_self hroot,ae_restrict_mem measurableSet_Icc] with t hta ht0 hty htI
  have htp:0<t:=lt_of_le_of_ne htI.1 (Ne.symm ht0)
  have htA:t<P.a:=lt_of_le_of_ne htI.2 hta
  have hne:∀i<k,t^2≠P.y i:=by
    intro i hi h
    have hh:=hty ⟨i,hi⟩
    apply hh
    change t=Real.sqrt (P.y i)
    rw [←h,Real.sqrt_sq htp.le]
  obtain ⟨j,hj,hl,hr⟩:=ordered_level P.y k P.hsorted (t^2) hne
  rw [P.hvalue t htp htA j hj hl hr]
  have hmag:(1:ℤ)≤|P.level j|:=by
    have hh : 0 < |P.level j| :=abs_pos.mpr (hn j hj)
    omega
  exact_mod_cast hmag

#print axioms profile_alternating
#print axioms profile_sign_aligned
#print axioms profile_tail_abs_lower
end WangMomentSharp
