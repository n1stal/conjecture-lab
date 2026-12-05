module
public import BE1974OrdinaryBase
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators

noncomputable def divLow (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => d ∈ A)

noncomputable def divHigh (m p : ℕ) (A : Finset ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => p*d ∈ A)

lemma divLow_sub (m : ℕ) (A : Finset ℕ) : divLow m A ⊆ m.divisors :=
  filter_subset _ _

lemma divHigh_sub (m p : ℕ) (A : Finset ℕ) : divHigh m p A ⊆ m.divisors :=
  filter_subset _ _

lemma div_subset_split {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p)
    (hpm : ¬ p ∣ m) {A : Finset ℕ} (hA : A ⊆ (m*p).divisors) :
    A = divLow m A ∪ (divHigh m p A).image (fun d => p*d) := by
  classical
  ext d
  constructor
  · intro hd
    have hdvd := Nat.dvd_of_mem_divisors (hA hd)
    by_cases hpd : p ∣ d
    · obtain ⟨e,he⟩ := hpd
      have hedvd : e ∣ m := Nat.dvd_of_mul_dvd_mul_left hp.pos
        (show p*e ∣ p*m from by simpa only [←he,Nat.mul_comm p m] using hdvd)
      have hem : e ∈ m.divisors := Nat.mem_divisors.mpr ⟨hedvd,hm.ne'⟩
      apply mem_union.mpr
      right
      apply mem_image.mpr
      exact ⟨e,mem_filter.mpr ⟨hem,by simpa only [←he] using hd⟩,he.symm⟩
    · have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hdm := hc.dvd_of_dvd_mul_right hdvd
      exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdm,hm.ne'⟩,hd⟩))
  · intro hd
    rcases mem_union.mp hd with hd|hd
    · exact (mem_filter.mp hd).2
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp he).2

lemma div_split_disjoint {m p : ℕ} (hpm : ¬ p ∣ m) (A : Finset ℕ) :
    Disjoint (divLow m A) ((divHigh m p A).image (fun d => p*d)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro d hd hq
  obtain ⟨e,he,heq⟩ := mem_image.mp hq
  have hdm := Nat.dvd_of_mem_divisors (divLow_sub m A hd)
  apply hpm
  exact (show p ∣ d from ⟨e,heq.symm⟩).trans hdm

lemma div_sum_split {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p)
    (hpm : ¬ p ∣ m) {A : Finset ℕ} (hA : A ⊆ (m*p).divisors) :
    divisorSubsetSum A = divisorSubsetSum (divLow m A) +
      p * divisorSubsetSum (divHigh m p A) := by
  classical
  have he := div_subset_split hm hp hpm hA
  conv_lhs => rw [he]
  unfold divisorSubsetSum
  rw [Finset.sum_union (div_split_disjoint hpm A)]
  have hinj : Set.InjOn (fun d : ℕ => p*d)
      (↑(divHigh m p A) : Set ℕ) := by
    intro d hd e heq h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [Finset.sum_image hinj,Finset.mul_sum]

/-- Encodes the four actual divisor subsets defining a prime root. -/
abbrev RootQuad := (Finset ℕ × Finset ℕ) × (Finset ℕ × Finset ℕ)

noncomputable def rootTable (m : ℕ) : Finset RootQuad :=
  (m.divisors.powerset ×ˢ m.divisors.powerset) ×ˢ
  (m.divisors.powerset ×ˢ m.divisors.powerset)

def RootValid (m p : ℕ) (q : RootQuad) : Prop :=
  q ∈ rootTable m ∧
  divisorSubsetSum q.1.2 ≠ divisorSubsetSum q.2.2 ∧
  divisorSubsetSum q.1.1 + p*divisorSubsetSum q.1.2 =
    divisorSubsetSum q.2.1 + p*divisorSubsetSum q.2.2

lemma rootTable_card (m : ℕ) : (rootTable m).card = 2^(4*m.divisors.card) := by
  simp only [rootTable,Finset.card_product,Finset.card_powerset]
  simp only [←pow_add]
  congr 1
  omega

lemma exists_root_quad {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p)
    (hpm : ¬ p ∣ m) (hbad : PrimitiveBad (m*p)) :
    ∃ q : RootQuad, RootValid m p q := by
  classical
  have hmlt : m < m*p := by nlinarith [hp.two_le]
  have hP := hbad.2.2 m (dvd_mul_right m p) hmlt
  have hf := hbad.2.1
  unfold HasP at hf
  push_neg at hf
  obtain ⟨A,B,hA,hB,hs,hn⟩ := hf
  let q : RootQuad := ((divLow m A,divHigh m p A),(divLow m B,divHigh m p B))
  refine ⟨q,?_⟩
  unfold RootValid
  refine ⟨?_,?_,?_⟩
  · simp only [q,rootTable,Finset.mem_product,Finset.mem_powerset]
    exact ⟨⟨divLow_sub _ _,divHigh_sub _ _ _⟩,⟨divLow_sub _ _,divHigh_sub _ _ _⟩⟩
  · change divisorSubsetSum (divHigh m p A) ≠ divisorSubsetSum (divHigh m p B)
    intro hh
    have h1 := div_sum_split hm hp hpm hA
    have h2 := div_sum_split hm hp hpm hB
    rw [hs,hh] at h1
    have hlow : divisorSubsetSum (divLow m A) = divisorSubsetSum (divLow m B) := by omega
    have hle := hP _ _ (divLow_sub _ _) (divLow_sub _ _) hlow
    have hhe := hP _ _ (divHigh_sub _ _ _) (divHigh_sub _ _ _) hh
    exact hn (by rw [div_subset_split hm hp hpm hA,div_subset_split hm hp hpm hB,hle,hhe])
  · exact (div_sum_split hm hp hpm hA).symm.trans
      (hs.trans (div_sum_split hm hp hpm hB))

lemma root_quad_unique {m p p' : ℕ} {q : RootQuad}
    (h : RootValid m p q) (h' : RootValid m p' q) : p = p' := by
  let a := divisorSubsetSum q.1.2
  let b := divisorSubsetSum q.2.2
  let c := divisorSubsetSum q.1.1
  let d := divisorSubsetSum q.2.1
  have hab : a ≠ b := h.2.1
  have h1 : c+p*a = d+p*b := h.2.2
  have h2 : c+p'*a = d+p'*b := h'.2.2
  have h1z : (c:ℤ)+(p:ℤ)*(a:ℤ) = (d:ℤ)+(p:ℤ)*(b:ℤ) := by exact_mod_cast h1
  have h2z : (c:ℤ)+(p':ℤ)*(a:ℤ) = (d:ℤ)+(p':ℤ)*(b:ℤ) := by exact_mod_cast h2
  have haz : (a:ℤ)-(b:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hz : ((p:ℤ)-(p':ℤ))*((a:ℤ)-(b:ℤ)) = 0 := by nlinarith only [h1z,h2z]
  have hpeq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right haz)
  exact_mod_cast hpeq

noncomputable def primitivePrimeExtensions (P : Finset ℕ) (m : ℕ) : Finset ℕ :=
  P.filter (fun p => Nat.Prime p ∧ ¬ p ∣ m ∧ PrimitiveBad (m*p))

lemma primitivePrimeExtensions_card (P : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    (primitivePrimeExtensions P m).card ≤ 2^(4*m.divisors.card) := by
  classical
  let R := primitivePrimeExtensions P m
  have hex (p : ℕ) (hp : p ∈ R) : ∃ q : RootQuad, RootValid m p q := by
    obtain ⟨hP,hq,hn,hbad⟩ := mem_filter.mp hp
    exact exists_root_quad hm hq hn hbad
  let f : ℕ → RootQuad := fun p =>
    if hp : p ∈ R then Classical.choose (hex p hp) else ((∅,∅),(∅,∅))
  have hf (p : ℕ) (hp : p ∈ R) : RootValid m p (f p) := by
    unfold f
    rw [dif_pos hp]
    exact Classical.choose_spec (hex p hp)
  have hcard : R.card ≤ (rootTable m).card :=
    Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) (by
      intro p hp p' hp' he
      have h := hf p hp
      rw [he] at h
      exact root_quad_unique h (hf p' hp'))
  rw [rootTable_card] at hcard
  exact hcard

/-- The uniform root cap used when the witness involves fewer than
888*t selected primes. -/
lemma primitivePrimeExtensions_small_card (P : Finset ℕ) {m t : ℕ}
    (hm : Squarefree m) (hc : m.primeFactors.card ≤ 888*t) :
    (primitivePrimeExtensions P m).card ≤ ordinaryRootCap t := by
  have h := primitivePrimeExtensions_card P (Nat.pos_of_ne_zero hm.ne_zero)
  rw [divisor_card_squarefree hm] at h
  apply h.trans
  unfold ordinaryRootCap
  apply pow_le_pow_right₀ (by norm_num)
  rw [pow_add]
  norm_num
  have hpow : (2:ℕ)^m.primeFactors.card ≤ 2^(888*t) :=
    pow_le_pow_right₀ (by norm_num) hc
  omega

end BenkoskiErdos1974
