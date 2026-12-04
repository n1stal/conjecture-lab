module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace FixedPermutation
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

/-- Exact integer rounding of a rational number with denominator L, using
one uniform seed, shared across all coordinates. Correlations between
rounding choices do not matter for the required first moments. -/
def cycleRound (L : ℕ) (a : ℤ) (k : Fin L) : ℤ :=
  a / (L:ℤ) + if k.val < (a % (L:ℤ)).toNat then 1 else 0

lemma cycleRound_sum {L : ℕ} (hL : 0<L) (a : ℤ) :
    (∑ k : Fin L, cycleRound L a k) = a := by
  have hLp : (0:ℤ)<(L:ℤ) := by exact_mod_cast hL
  have hr0 : 0 ≤ a % (L:ℤ) := Int.emod_nonneg _ hLp.ne'
  have hrlt : a % (L:ℤ) < (L:ℤ) := Int.emod_lt_of_pos _ hLp
  have hrem : (a % (L:ℤ)).toNat ≤ L := by omega
  have hsum : (∑ k : Fin L, if k.val < (a % (L:ℤ)).toNat then (1:ℤ) else 0) =
      ((a % (L:ℤ)).toNat:ℤ) := by
    rw [← Finset.sum_filter]
    have hc : (Finset.univ.filter (fun k : Fin L =>
        k.val < (a % (L:ℤ)).toNat)).card=(a % (L:ℤ)).toNat := by
      rw [Fin.card_filter_val_lt,min_eq_right hrem]
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,hc]
  unfold cycleRound
  rw [Finset.sum_add_distrib,hsum,Int.toNat_of_nonneg hr0]
  simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Int.mul_ediv_add_emod a (L:ℤ)

lemma cycleRound_bounds {L : ℕ} (hL : 0<L) (a : ℤ) (k : Fin L) :
    a-(L:ℤ) ≤ (L:ℤ)*cycleRound L a k ∧
      (L:ℤ)*cycleRound L a k ≤ a+(L:ℤ) := by
  have hLp : (0:ℤ)<(L:ℤ) := by exact_mod_cast hL
  have hr0 : 0 ≤ a % (L:ℤ) := Int.emod_nonneg _ hLp.ne'
  have hrlt : a % (L:ℤ) < (L:ℤ) := Int.emod_lt_of_pos _ hLp
  have he := Int.mul_ediv_add_emod a (L:ℤ)
  unfold cycleRound
  split
  · rw [mul_add,mul_one]
    omega
  · rw [add_zero]
    omega

section Integer

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An integer point in the weighted-sum hyperplane can be rounded in a
single finite uniform mixture to the constant-vector first moment.
The positive total N is at least S^2, where S is the total cycle size;
this generous bound ensures even the corrected anchor count is nonnegative. -/
theorem integer_uniform_counts (d : ι→ℕ) (hd : ∀ i,0<d i) (j : ι)
    (N : ℕ) (z : ι→ℤ) (hz : ∑ i,(d i:ℤ)*z i=(N:ℤ))
    (hN : (∑ i,d i)^2≤N) :
    let L := (∑ i,d i)*d j
    ∃ u : Fin L→ι→ℤ,
      (∀ k i,0≤u k i) ∧
      (∀ k,∑ i,(d i:ℤ)*u k i=(N:ℤ)) ∧
      (∀ i,∑ k,u k i=(d j:ℤ)*(N:ℤ)) := by
  classical
  let S : ℕ := ∑ i,d i
  let L : ℕ := S*d j
  let R : Finset ι := Finset.univ.erase j
  let a : ι→ℤ := fun i => (N:ℤ)-(S:ℤ)*z i
  let v : Fin L→ι→ℤ := fun k i => cycleRound L (a i) k
  let u : Fin L→ι→ℤ := fun k i =>
    if i=j then z j-∑ t∈R,(d t:ℤ)*v k t else z i+(d j:ℤ)*v k i
  have hsd : d j≤S := by
    exact Finset.single_le_sum (fun i (_:i∈(Finset.univ:Finset ι))=>Nat.zero_le (d i))
      (Finset.mem_univ j)
  have hS : 0<S := (hd j).trans_le hsd
  have hL : 0<L := Nat.mul_pos hS (hd j)
  have hSi : (0:ℤ)<(S:ℤ) := by exact_mod_cast hS
  have hdji : (0:ℤ)<(d j:ℤ) := by exact_mod_cast hd j
  have hLi : (L:ℤ)=(S:ℤ)*(d j:ℤ) := by simp [L]
  have hNi : (S:ℤ)*(S:ℤ)≤(N:ℤ) := by
    exact_mod_cast (show S*S≤N by simpa only [S,pow_two] using hN)
  have hLN : (L:ℤ)≤(N:ℤ) := by
    exact_mod_cast (show L≤N from
      (Nat.mul_le_mul_left S hsd).trans (by simpa only [S,pow_two] using hN))
  have hRest (f : ι→ℤ) :
      (∑ i∈R,f i)+f j=∑ i,f i := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hR (i : ι) (hi : i∈R) : i≠j := (Finset.mem_erase.mp hi).1
  have hRweight : (∑ i∈R,(d i:ℤ))=(S:ℤ)-(d j:ℤ) := by
    have h := hRest (fun i=>(d i:ℤ))
    have hSsum : (∑ i,(d i:ℤ))=(S:ℤ) := by simp [S]
    rw [hSsum] at h
    linarith only [h]
  have hzR : (∑ i∈R,(d i:ℤ)*z i)+(d j:ℤ)*z j=(N:ℤ) := by
    rw [hRest,hz]
  have huR (k : Fin L) :
      (∑ i∈R,(d i:ℤ)*u k i)=
        (∑ i∈R,(d i:ℤ)*z i)+(d j:ℤ)*(∑ i∈R,(d i:ℤ)*v k i) := by
    calc
      _ = ∑ i∈R,((d i:ℤ)*z i+(d j:ℤ)*((d i:ℤ)*v k i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show u k i=z i+(d j:ℤ)*v k i by simp [u,hR i hi]]
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]
  have hutotal (k : Fin L) : ∑ i,(d i:ℤ)*u k i=(N:ℤ) := by
    rw [← hRest (fun i=>(d i:ℤ)*u k i),huR]
    rw [show u k j=z j-∑ t∈R,(d t:ℤ)*v k t by simp [u]]
    calc
      _ = (∑ i∈R,(d i:ℤ)*z i)+(d j:ℤ)*z j := by ring
      _ = _ := hzR
  have huScale (k : Fin L) (i : ι) (hi : i≠j) :
      (S:ℤ)*u k i=(N:ℤ)+((L:ℤ)*v k i-a i) := by
    simp only [u,ite_eq_right hi]
    rw [hLi]
    dsimp only [a]
    ring
  have huUpper (k : Fin L) (i : ι) (hi : i≠j) :
      (S:ℤ)*u k i≤(N:ℤ)+(L:ℤ) := by
    have h := (cycleRound_bounds hL (a i) k).2
    change (L:ℤ)*v k i≤a i+(L:ℤ) at h
    rw [huScale k i hi]
    linarith only [h]
  have huNonanchor (k : Fin L) (i : ι) (hi : i≠j) : 0≤u k i := by
    have h := (cycleRound_bounds hL (a i) k).1
    change a i-(L:ℤ)≤(L:ℤ)*v k i at h
    have hp : 0≤(S:ℤ)*u k i := by
      rw [huScale k i hi]
      linarith only [h,hLN]
    by_contra! hn
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hSi hn)
  have huAnchor (k : Fin L) : 0≤u k j := by
    have hupper : (∑ i∈R,(d i:ℤ)*((S:ℤ)*u k i))≤
        ((S:ℤ)-(d j:ℤ))*((N:ℤ)+(L:ℤ)) := by
      calc
        _ ≤ ∑ i∈R,(d i:ℤ)*((N:ℤ)+(L:ℤ)) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (huUpper k i (hR i hi)) (by positivity)
        _ = _ := by rw [← Finset.sum_mul,hRweight]
    have hscale : (∑ i∈R,(d i:ℤ)*((S:ℤ)*u k i))+
        (d j:ℤ)*((S:ℤ)*u k j)=(S:ℤ)*(N:ℤ) := by
      calc
        _ = ∑ i,(d i:ℤ)*((S:ℤ)*u k i) := hRest _
        _ = (S:ℤ)*(∑ i,(d i:ℤ)*u k i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hutotal]
    have he : (S:ℤ)*(N:ℤ)-((S:ℤ)-(d j:ℤ))*((N:ℤ)+(L:ℤ))=
        (d j:ℤ)*((N:ℤ)-(S:ℤ)*((S:ℤ)-(d j:ℤ))) := by
      rw [hLi]
      ring
    have hbase : 0≤(N:ℤ)-(S:ℤ)*((S:ℤ)-(d j:ℤ)) := by
      have hpos : 0≤(S:ℤ)*(d j:ℤ) := mul_nonneg hSi.le hdji.le
      nlinarith only [hNi,hpos]
    have hp : 0≤(d j:ℤ)*((N:ℤ)-(S:ℤ)*((S:ℤ)-(d j:ℤ))) := mul_nonneg hdji.le hbase
    have hf : 0≤(d j:ℤ)*((S:ℤ)*u k j) := by linarith only [hp,he,hupper,hscale]
    by_contra! hn
    exact (not_lt_of_ge hf) (mul_neg_of_pos_of_neg hdji (mul_neg_of_pos_of_neg hSi hn))
  have hunonneg (k : Fin L) (i : ι) : 0≤u k i := by
    by_cases hi:i=j
    · subst i
      exact huAnchor k
    · exact huNonanchor k i hi
  have hvsum (i : ι) : ∑ k:Fin L,v k i=a i := cycleRound_sum hL _
  have hmeanNonanchor (i : ι) (hi : i≠j) :
      ∑ k:Fin L,u k i=(d j:ℤ)*(N:ℤ) := by
    calc
      _ = ∑ k:Fin L,(z i+(d j:ℤ)*v k i) := by
        apply Finset.sum_congr rfl
        intro k _
        simp [u,hi]
      _ = (L:ℤ)*z i+(d j:ℤ)*a i := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hvsum]
        simp [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = _ := by
        rw [hLi]
        dsimp [a]
        ring
  have hmeanAnchor : ∑ k:Fin L,u k j=(d j:ℤ)*(N:ℤ) := by
    have hsumtotal : (∑ i,(d i:ℤ)*(∑ k:Fin L,u k i))=(L:ℤ)*(N:ℤ) := by
      calc
        _ = ∑ k:Fin L,∑ i,(d i:ℤ)*u k i := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        _ = _ := by simp [hutotal,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← hRest (fun i=>(d i:ℤ)*(∑ k:Fin L,u k i))] at hsumtotal
    have hnonanchor : (∑ i∈R,(d i:ℤ)*(∑ k:Fin L,u k i))=
        ((S:ℤ)-(d j:ℤ))*((d j:ℤ)*(N:ℤ)) := by
      calc
        _ = ∑ i∈R,(d i:ℤ)*((d j:ℤ)*(N:ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hmeanNonanchor i (hR i hi)]
        _ = _ := by rw [← Finset.sum_mul,hRweight]
    rw [hnonanchor,hLi] at hsumtotal
    have he : (d j:ℤ)*(∑ k:Fin L,u k j)=(d j:ℤ)*((d j:ℤ)*(N:ℤ)) := by
      nlinarith only [hsumtotal]
    exact mul_left_cancel₀ hdji.ne' he
  change ∃ w:Fin L→ι→ℤ, _
  refine ⟨u,hunonneg,hutotal,?_⟩
  intro i
  by_cases hi:i=j
  · subst i
    exact hmeanAnchor
  · exact hmeanNonanchor i hi

end Integer

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- All integral cycle counts can be made genuinely nonnegative while
retaining the exact constant-vector mean. Uniform seed weights suffice;
no irrational probability or independent product of rounded coefficients
is required. -/
theorem exists_uniform_counts (d : ι→ℕ) (hd : ∀ i,0<d i)
    (h : ∃ n:ℕ,∃ z:ι→ℤ,∑ i,(d i:ℤ)*z i=(2:ℤ)^n) :
    ∃ n K:ℕ, ∃ c:Fin K→ι→ℕ, ∃ w:Fin K→ℝ,
      (∀ k,0≤w k) ∧ (∑ k,w k)=1 ∧
      (∀ k,∑ i,d i*c k i=2^n) ∧
      (∀ i,∑ k,w k*(c k i:ℝ)=(2:ℝ)^n/(∑ j,(d j:ℝ))) := by
  classical
  obtain ⟨n0,z0,hz0⟩ := h
  let j : ι := Classical.choice (inferInstance : Nonempty ι)
  let S : ℕ := ∑ i,d i
  let B : ℕ := S^2
  let n : ℕ := n0+B
  let N : ℕ := 2^n
  let L : ℕ := S*d j
  let z : ι→ℤ := fun i => (2:ℤ)^B*z0 i
  have hN : (∑ i,d i)^2≤N := by
    change B≤2^n
    exact (show B<2^B from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [n]; omega))
  have hz : ∑ i,(d i:ℤ)*z i=(N:ℤ) := by
    calc
      _ = ∑ i,(2:ℤ)^B*((d i:ℤ)*z0 i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        ring
      _ = (2:ℤ)^B*(2:ℤ)^n0 := by rw [← Finset.mul_sum,hz0]
      _ = _ := by simp [N,n,pow_add,mul_comm]
  have hsd : d j≤S := Finset.single_le_sum
    (fun i (_:i∈(Finset.univ:Finset ι))=>Nat.zero_le (d i)) (Finset.mem_univ j)
  have hS : 0<S := (hd j).trans_le hsd
  have hL : 0<L := Nat.mul_pos hS (hd j)
  obtain ⟨u,hu0,huT,huM⟩ := integer_uniform_counts d hd j N z hz hN
  let c : Fin L→ι→ℕ := fun k i => (u k i).toNat
  have hc (k : Fin L) (i : ι) : (c k i:ℤ)=u k i := Int.toNat_of_nonneg (hu0 k i)
  have hct (k : Fin L) : ∑ i,d i*c k i=N := by
    have h' : ((∑ i,d i*c k i:ℕ):ℤ)=(N:ℤ) := by
      simp only [Nat.cast_sum,Nat.cast_mul,hc]
      exact huT k
    exact_mod_cast h'
  have hcm (i : ι) : ∑ k:Fin L,c k i=d j*N := by
    have h' : ((∑ k:Fin L,c k i:ℕ):ℤ)=((d j*N:ℕ):ℤ) := by
      simp only [Nat.cast_sum,Nat.cast_mul,hc]
      exact huM i
    exact_mod_cast h'
  have hSr : (0:ℝ)<(S:ℝ) := by exact_mod_cast hS
  have hLr : (0:ℝ)<(L:ℝ) := by exact_mod_cast hL
  have hdjr : (0:ℝ)<(d j:ℝ) := by exact_mod_cast hd j
  have hsumD : (∑ i,(d i:ℝ))=(S:ℝ) := by simp [S]
  refine ⟨n,L,c,fun _=>(L:ℝ)⁻¹,?_,?_,hct,?_⟩
  · intro _
    exact inv_nonneg.mpr hLr.le
  · simp [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hLr.ne']
  · intro i
    calc
      _ = (L:ℝ)⁻¹*(∑ k:Fin L,(c k i:ℝ)) := by rw [Finset.mul_sum]
      _ = (L:ℝ)⁻¹*((d j*N:ℕ):ℝ) := by rw [← Nat.cast_sum,hcm]
      _ = (2:ℝ)^n/(∑ j,(d j:ℝ)) := by
        rw [hsumD]
        simp only [L,N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        field_simp [hSr.ne',hdjr.ne'] <;> ring

#print axioms integer_uniform_counts
#print axioms exists_uniform_counts
end FixedPermutation
