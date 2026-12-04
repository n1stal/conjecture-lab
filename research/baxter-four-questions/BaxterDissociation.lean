module
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- No nonzero signed integer relation of total order at most r. -/
def Dissociated (r:ℕ){m:ℕ}(a:Fin m→ℕ):Prop :=
  ∀ c:Fin m→ℤ,(∑ i,(c i).natAbs)≤r →
    (∑ i,c i*(a i:ℤ))=0 → ∀ i,c i=0

def nzSupport {m:ℕ}(c:Fin m→ℤ):Finset (Fin m) :=
  Finset.univ.filter (fun i => c i≠0)

lemma support_mem {m:ℕ}(c:Fin m→ℤ)(i:Fin m):
    i∈nzSupport c ↔ c i≠0 := by simp [nzSupport]

lemma support_card_le {m:ℕ}(c:Fin m→ℤ):(nzSupport c).card≤∑ i,(c i).natAbs := by
  calc
    _ = ∑ i∈nzSupport c,(1:ℕ) := by simp
    _ ≤ ∑ i∈nzSupport c,(c i).natAbs := by
      apply Finset.sum_le_sum
      intro i hi
      have h:c i≠0 := (support_mem c i).mp hi
      have hp:(c i).natAbs≠0 := fun he => h (Int.natAbs_eq_zero.mp he)
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i hi hn => Nat.zero_le _)

/-- Vandermonde injectivity by successive support elimination,
without a determinant or root-counting convention. -/
theorem moments_support_zero {m r:ℕ}(x:Fin m→ℤ)(hx:Function.Injective x)
    (c:Fin m→ℤ)(hc:(nzSupport c).card≤r)
    (hMom:∀ j:ℕ,j<r→(∑ i,c i*(x i)^j)=0):∀ i,c i=0 := by
  induction r generalizing c with
  | zero =>
    intro i
    by_contra hi
    have hp:0<(nzSupport c).card := Finset.card_pos.mpr ⟨i,(support_mem c i).mpr hi⟩
    omega
  | succ r ih =>
    by_cases hz:∀ i,c i=0
    · exact hz
    · push Not at hz
      obtain ⟨a,ha⟩ := hz
      let b:Fin m→ℤ := fun i => c i*(x i-x a)
      have hbsub:nzSupport b ⊆ (nzSupport c).erase a := by
        intro i hi
        have hn := (support_mem b i).mp hi
        apply Finset.mem_erase.mpr
        constructor
        · intro he
          subst i
          exact hn (by simp [b])
        · apply (support_mem c i).mpr
          intro he
          exact hn (by simp [b,he])
      have hbcard:(nzSupport b).card≤r := by
        have hp := Finset.card_le_card hbsub
        rw [Finset.card_erase_of_mem ((support_mem c a).mpr ha)] at hp
        omega
      have hbMom(j:ℕ)(hj:j<r):(∑ i,b i*(x i)^j)=0 := by
        calc
          _ = ∑ i,(c i*(x i)^(j+1)-x a*(c i*(x i)^j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            unfold b
            rw [pow_succ]
            ring
          _ = _ := by
            rw [Finset.sum_sub_distrib,←Finset.mul_sum,hMom (j+1) (by omega),
              hMom j (by omega),mul_zero,sub_zero]
      have hb := ih b hbcard hbMom
      have hother(i:Fin m)(hi:i≠a):c i=0 := by
        have he:c i*(x i-x a)=0 := hb i
        rcases mul_eq_zero.mp he with h|h
        · exact h
        · exact False.elim (hi (hx (sub_eq_zero.mp h)))
      have h0 := hMom 0 (by omega)
      simp only [pow_zero,mul_one] at h0
      rw [Finset.sum_eq_single a] at h0
      · exact False.elim (ha h0)
      · intro i hi hne
        exact hother i hne
      · simp

/-- Integral signed base-B digits of magnitude <B cannot have a
nontrivial zero expansion. Carries are excluded literally, rather
than assuming a bounded relation is digitwise zero. -/
theorem small_digit_zero {r:ℕ}(B:ℕ)(hB:0<B)(s:Fin r→ℤ)
    (hs:∀ j,(s j).natAbs<B)
    (h:∑ j,s j*(B:ℤ)^j.val=0):∀ j,s j=0 := by
  induction r with
  | zero => intro j;exact Fin.elim0 j
  | succ r ih =>
    rw [Fin.sum_univ_succ] at h
    have hsum:
        (∑ j:Fin r,s j.succ*(B:ℤ)^(j.succ).val)=
          (B:ℤ)*(∑ j:Fin r,s j.succ*(B:ℤ)^j.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Fin.val_succ,pow_succ]
      ring
    rw [hsum,Fin.val_zero,pow_zero,mul_one] at h
    let T:ℤ := ∑ j:Fin r,s j.succ*(B:ℤ)^j.val
    have hfirst:s 0=-(B:ℤ)*T := by change s 0+(B:ℤ)*T=0 at h;linarith
    have hnat:(s 0).natAbs=B*T.natAbs := by
      rw [hfirst,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    have ht:T=0 := by
      by_contra ht
      have hnn:T.natAbs≠0 := fun hn => ht (Int.natAbs_eq_zero.mp hn)
      have hle:B≤B*T.natAbs := by
        simpa using Nat.mul_le_mul_left B (show 1≤T.natAbs by omega)
      have hz:=hs (0:Fin (r+1))
      rw [hnat] at hz
      omega
    have h0:s 0=0 := by simp [hfirst,ht]
    have htail:=ih (fun j => s j.succ) (fun j => hs j.succ) ht
    intro j
    refine Fin.cases h0 htail j

def digitBase (r m:ℕ):ℕ := r*m^r+1
def digitExponent (r m:ℕ)(i:Fin m):ℕ :=
  ∑ j:Fin r,(i.val+1)^j.val*(digitBase r m)^j.val

lemma digitBase_pos (r m:ℕ):0<digitBase r m := by unfold digitBase;omega

/-- Explicit moment-encoding, polynomial for each fixed relation
order, supplies a genuinely dissociated bank. -/
theorem digit_exponents_dissociated (r m:ℕ)(hm:0<m):
    Dissociated r (digitExponent r m) := by
  intro c hc heq
  let B := digitBase r m
  let s:Fin r→ℤ := fun j => ∑ i:Fin m,c i*((i.val+1:ℕ):ℤ)^j.val
  have hs(j:Fin r):(s j).natAbs<B := by
    have hle:(s j).natAbs≤r*m^r := by
      calc
        _ ≤ ∑ i:Fin m,(c i*((i.val+1:ℕ):ℤ)^j.val).natAbs :=
          Int.natAbs_sum_le _ _
        _ = ∑ i:Fin m,(c i).natAbs*(i.val+1)^j.val := by
          simp_rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
        _ ≤ ∑ i:Fin m,(c i).natAbs*m^r := by
          apply Finset.sum_le_sum
          intro i hi
          apply Nat.mul_le_mul_left
          calc
            (i.val+1)^j.val ≤ m^j.val := Nat.pow_le_pow_left (by omega) _
            _ ≤ m^r := Nat.pow_le_pow_right hm (by omega)
        _ = (∑ i:Fin m,(c i).natAbs)*m^r := by rw [Finset.sum_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    unfold B digitBase
    omega
  have hsum:(∑ j:Fin r,s j*(B:ℤ)^j.val)=0 := by
    unfold s
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h(i:Fin m):
        (∑ j:Fin r,c i*((i.val+1:ℕ):ℤ)^j.val*(B:ℤ)^j.val)=
          c i*(digitExponent r m i:ℤ) := by
      unfold digitExponent
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold B
      ring
    simp_rw [h]
    exact heq
  have h0:=small_digit_zero B (digitBase_pos r m) s hs hsum
  apply moments_support_zero (fun i:Fin m => ((i.val+1:ℕ):ℤ))
  · intro i j hij
    apply Fin.ext
    change ((i.val+1:ℕ):ℤ)=((j.val+1:ℕ):ℤ) at hij
    have he:i.val+1=j.val+1 := by exact_mod_cast hij
    omega
  · exact (support_card_le c).trans hc
  · intro j hj
    exact h0 ⟨j,hj⟩

lemma digit_exponent_bound (r m:ℕ)(hm:0<m)(i:Fin m):
    digitExponent r m i≤r*m^r*(digitBase r m)^r := by
  unfold digitExponent
  calc
    _ ≤ ∑ j:Fin r,m^r*(digitBase r m)^r := by
      apply Finset.sum_le_sum
      intro j hj
      apply Nat.mul_le_mul
      · exact (Nat.pow_le_pow_left (by omega : i.val+1≤m) _).trans
          (Nat.pow_le_pow_right hm (by omega))
      · exact Nat.pow_le_pow_right (digitBase_pos r m) (by omega)
    _ = _ := by simp [mul_assoc]

/-- Polynomial cap in the state-size parameter with fixed k.
The exponent is deliberately conservative. -/
theorem exists_bounded_dissociated (k:ℕ)(hk:0<k):
    ∃ E N0:ℕ,∀ n:ℕ,N0≤n→0<n→
      ∃ a:Fin (n^(4*(k+1)))→ℕ,
        Dissociated (4*k) a ∧ ∀ i,a i≤n^E := by
  let r:=4*k
  let h:=4*(k+1)
  let E:=1+h*r+(h*r+1)*r
  let N0:=max 2 (r+1)
  refine ⟨E,N0,?_⟩
  intro n hn hn0
  let m:=n^h
  have hm:0<m := Nat.pow_pos hn0
  have hnR:r+1≤n := le_trans (le_max_right _ _) hn
  have hD:digitBase r m≤n^(h*r+1) := by
    have hm1:1≤m^r := Nat.pow_pos hm
    calc
      digitBase r m = r*m^r+1 := rfl
      _ ≤ (r+1)*m^r := by rw [Nat.add_mul,one_mul];omega
      _ ≤ n*m^r := Nat.mul_le_mul_right _ hnR
      _ = _ := by unfold m;rw [←pow_mul,pow_succ];ac_rfl
  refine ⟨digitExponent r m,digit_exponents_dissociated r m hm,?_⟩
  intro i
  calc
    _ ≤ r*m^r*(digitBase r m)^r := digit_exponent_bound r m hm i
    _ ≤ n*m^r*(n^(h*r+1))^r := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left hD _)
    _ = n^E := by
      unfold E m
      simp only [←pow_mul]
      rw [←pow_succ',←pow_add]
      congr 1
      omega

#print axioms moments_support_zero
#print axioms small_digit_zero
#print axioms digit_exponents_dissociated
#print axioms exists_bounded_dissociated
end BaxterNLFT
