module
public import MomentTailAlternates

@[expose] public section
open Polynomial Set MeasureTheory Filter Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I]

noncomputable def intSign (x:ℝ):ℤ:=if 0≤x then 1 else -1

theorem cast_intSign (x:ℝ):(intSign x:ℝ)=tailSign x:=by
  unfold intSign tailSign
  split <;> norm_num

noncomputable def stepLevel (v:I→ℝ)(y:ℕ→ℝ)(j:ℕ):ℤ := by
  classical
  exact ∑ i, if v i≠0 ∧ ¬∃l<j,(v i)^2=y l then intSign (v i) else 0

theorem level_matches (v:I→ℝ)(i0:I)(a:ℝ)(y:ℕ→ℝ)(k:ℕ)
    (htop:v i0=a)(ha:0<a)
    (_hy:∀i<k,y i<a^2)
    (hcls:∀i≠i0,v i=0∨∃l<k,(v i)^2=y l)
    (_hs:∀ i j,i < j → j < k → y i < y j)
    (t:ℝ)(ht:0<t)(hta:t<a)(j:ℕ)(_hj:j≤k)
    (hl:∀i<j,y i<t^2)(hr:∀i,j ≤ i → i < k → t^2 < y i):
    signedTail v t=(stepLevel v y j:ℝ):=by
  classical
  unfold signedTail stepLevel
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hiff : t∈Set.Ioc 0 |v i| ↔ v i≠0 ∧ ¬∃l<j,(v i)^2=y l :=by
    constructor
    · intro hx
      refine ⟨?_,?_⟩
      · intro h;rw [h,abs_zero] at hx;linarith [hx.2]
      · rintro ⟨l,hlj,he⟩
        have ht2:t^2≤(v i)^2:=by
          have hle:=mul_le_mul hx.2 hx.2 ht.le (abs_nonneg _)
          nlinarith [sq_abs (v i)]
        rw [he] at ht2
        linarith [hl l hlj]
    · rintro ⟨hn,hno⟩
      refine ⟨ht,?_⟩
      by_cases he:i=i0
      · subst i;rw [htop,abs_of_pos ha];exact hta.le
      · rcases hcls i he with hz|⟨l,hlk,hvl⟩
        · contradiction
        · have hjl:j≤l:=by by_contra hh;exact hno ⟨l,by omega,hvl⟩
          have htl:=hr l hjl hlk
          rw [←hvl] at htl
          by_contra hh
          have hp:|v i|<t:=lt_of_not_ge hh
          have hsq:=mul_lt_mul_of_pos_left hp (show 0<t+|v i| by positivity)
          nlinarith [sq_abs (v i)]
  by_cases h:t∈Set.Ioc 0 |v i|
  · simp only [indicator_of_mem h,ite_eq_left (hiff.mp h),cast_intSign]
  · simp only [indicator_of_notMem h,ite_eq_right (fun he=>h (hiff.mpr he))]

theorem level_at_top (v:I→ℝ)(i0:I)(a:ℝ)(y:ℕ→ℝ)(k:ℕ)
    (htop:v i0=a)(ha:0<a)
    (hy:∀i<k,y i<a^2)
    (hcls:∀i≠i0,v i=0∨∃l<k,(v i)^2=y l):
    stepLevel v y k=1:=by
  classical
  unfold stepLevel
  rw [Finset.sum_eq_single i0]
  · have h : v i0≠0 ∧ ¬∃l<k,(v i0)^2=y l:=by
      rw [htop]
      refine ⟨ha.ne',?_⟩
      rintro ⟨l,hl,he⟩
      linarith [hy l hl]
    rw [ite_eq_left h,htop,intSign,ite_eq_left ha.le]
  · intro i hi hne
    rcases hcls i hne with h|⟨l,hl,he⟩
    · simp[h]
    · simp[show ∃l<k,(v i)^2=y l from ⟨l,hl,he⟩]
  · simp

noncomputable def actualTailProfile (v:I→ℝ)(i0:I)(a:ℝ)(y:ℕ→ℝ)(k:ℕ)
    (htop:v i0=a)(ha:0<a)(hy0:∀i<k,0<y i)(hy:∀i<k,y i<a^2)
    (hcls:∀i≠i0,v i=0∨∃l<k,(v i)^2=y l)
    (hs:∀ i j,i < j → j < k → y i < y j):TailProfile v k where
  a:=a
  y:=y
  level:=stepLevel v y
  ha:=ha
  hy0:=hy0
  hya:=hy
  hsorted:=hs
  hv:=fun i=>by
    by_cases he:i=i0
    · subst i;rw [htop,abs_of_pos ha]
    · rcases hcls i he with h|⟨l,hl,he⟩
      · simp[h,ha.le]
      · have hsq: (v i)^2<a^2:=by rw[he];exact hy l hl
        by_contra hh
        have hp : a < |v i| :=lt_of_not_ge hh
        nlinarith [sq_abs (v i),mul_pos (sub_pos.mpr hp) (show 0<a+|v i| by positivity)]
  htop:=level_at_top v i0 a y k htop ha hy hcls
  hvalue:=fun t ht hta j hj hl hr=>level_matches v i0 a y k htop ha hy hcls hs t ht hta j hj hl hr

theorem stepLevel_jump (v:I→ℝ)(y:ℕ→ℝ)(k:ℕ)(j:ℕ)(hj:j<k)
    (hy0:∀i<k,0<y i)(hs:∀ i l,i < l → l < k → y i < y l):
    stepLevel v y j-stepLevel v y (j+1)=
      ∑ i,if (v i)^2=y j then intSign (v i) else 0:=by
  classical
  unfold stepLevel
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he:(v i)^2=y j
  · have hn:v i≠0:=by
      intro hz;rw [hz] at he;norm_num at he;linarith [hy0 j hj]
    have hnprev:¬∃l<j,(v i)^2=y l:=by
      rintro ⟨l,hl,hlv⟩
      linarith [hs l j hl hj]
    have hnext:∃l<j+1,(v i)^2=y l:=⟨j,by omega,he⟩
    rw [ite_eq_left ⟨hn,hnprev⟩,ite_eq_right (fun h=>h.2 hnext),sub_zero,ite_eq_left he]
  · have hh : (∃l<j+1,(v i)^2=y l)↔(∃l<j,(v i)^2=y l):=by
      constructor
      · rintro ⟨l,hl,hle⟩
        have hne:l≠j:=by intro h;subst l;contradiction
        exact ⟨l,by omega,hle⟩
      · rintro ⟨l,hl,hle⟩;exact ⟨l,by omega,hle⟩
    by_cases hA:v i≠0 ∧ ¬∃ l<j,(v i)^2=y l
    · have hB:v i≠0 ∧ ¬∃ l<j+1,(v i)^2=y l:=⟨hA.1,fun h=>hA.2 (hh.mp h)⟩
      rw [ite_eq_left hA,ite_eq_left hB,sub_self,ite_eq_right he]
    · have hB:¬(v i≠0 ∧ ¬∃ l<j+1,(v i)^2=y l):=fun h=>hA ⟨h.1,fun h0=>h.2 (hh.mpr h0)⟩
      rw [ite_eq_right hA,ite_eq_right hB,sub_self,ite_eq_right he]

#print axioms level_matches
#print axioms actualTailProfile
#print axioms stepLevel_jump
end WangMomentSharp
