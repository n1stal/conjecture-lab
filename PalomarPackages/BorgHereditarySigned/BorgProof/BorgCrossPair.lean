module

public import BorgProof.BorgCrossKernelUpper
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Borg's exact arbitrary hereditary family pair product inequality.
The centered non-antipodal multiplier adapts Ellis--Filmus--Friedgut,
arXiv:2609.28404v3 §2 (October 2026); no theorem from that preprint is
an assumed premise in this source. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators

namespace BorgCross
open Walsh Kernel
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma p_independent (A : Family α) :
    Frob.IndependentOn (Finset.univ : Finset {T : Finset α // T ∈ A})
      (fun a => p a.val) := by
  classical
  intro c hz a ha
  by_contra hn
  let s : Finset {T : Finset α // T ∈ A} :=
    Finset.univ.filter (fun j => c j ≠ 0)
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hn⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun j => j.val.card) hs
  have hnj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hsum :
      (∑ r : {T : Finset α // T ∈ A}, c r*p r.val j.val) = c j := by
    rw [Finset.sum_eq_single j]
    · simp [p]
    · intro r _ hr
      by_cases hab : j.val ⊆ r.val
      · have hne : j.val ≠ r.val :=
          fun h => hr (Subtype.ext h.symm)
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab,hne⟩)
        have hc : c r = 0 := by
          by_contra hc
          exact (not_le_of_gt hlt) (hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
        simp [hc]
      · simp [p,hab]
    · simp
  have h := hz j.val
  rw [hsum] at h
  exact hnj h

lemma q_independent (A : Family α) :
    Frob.IndependentOn (Finset.univ : Finset {T : Finset α // T ∈ A})
      (fun a => q a.val) := by
  classical
  intro c hc
  apply p_independent A c
  intro X
  have he :
      (∑ r : {T : Finset α // T ∈ A}, c r*q r.val X) =
        chi Finset.univ X*(∑ r : {T : Finset α // T ∈ A}, c r*p r.val X) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    unfold q
    ring
  have hh := hc X
  rw [he] at hh
  exact (mul_eq_zero.mp hh).resolve_left (chi_ne_zero _ _)

/-- Combining two independent families with distinct eigenvalues. -/
lemma independent_two {κ ι₁ ι₂ : Type*} [Fintype κ] [Fintype ι₁] [Fintype ι₂]
    (L : κ → κ → ℚ) (v₁ : ι₁ → κ → ℚ) (v₂ : ι₂ → κ → ℚ) (a b : ℚ)
    (I₁ : Frob.IndependentOn Finset.univ v₁)
    (I₂ : Frob.IndependentOn Finset.univ v₂)
    (h₁ : ∀ i x, Frob.act L (v₁ i) x = a*v₁ i x)
    (h₂ : ∀ i x, Frob.act L (v₂ i) x = b*v₂ i x)
    (hab : a ≠ b) :
    Frob.IndependentOn Finset.univ (Sum.elim v₁ v₂) := by
  classical
  intro c hc z _
  let u : κ → ℚ := fun x => ∑ i : ι₁, c (Sum.inl i)*v₁ i x
  let v : κ → ℚ := fun x => ∑ i : ι₂, c (Sum.inr i)*v₂ i x
  have hzero (x : κ) : u x+v x=0 := by
    simpa only [u,v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hc x
  have hu (x : κ) : Frob.act L u x=a*u x := by
    unfold u
    rw [Frob.act_comb]
    simp_rw [h₁]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hv (x : κ) : Frob.act L v x=b*v x := by
    unfold v
    rw [Frob.act_comb]
    simp_rw [h₂]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hm (x : κ) : a*u x+b*v x=0 := by
    have he := Frob.act_add L u v x
    rw [hu,hv] at he
    have hleft : Frob.act L (fun y => u y+v y) x=0 := by
      unfold Frob.act
      simp [hzero]
    rw [hleft] at he
    exact he.symm
  have huz (x : κ) : u x=0 := by
    have hp : (a-b)*u x=0 := by
      calc
        (a-b)*u x = (a*u x+b*v x)-b*(u x+v x) := by ring
        _ = 0 := by rw [hm,hzero]; ring
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hab)
  have hvz (x : κ) : v x=0 := by
    have he := hzero x
    rwa [huz,zero_add] at he
  cases z with
  | inl j => exact I₁ (fun i => c (Sum.inl i)) huz j (Finset.mem_univ _)
  | inr j => exact I₂ (fun i => c (Sum.inr i)) hvz j (Finset.mem_univ _)

lemma p_support (D : Family α) (hD : Hereditary D)
    {a : Finset α} (ha : a ∈ D) (X : Finset α) (hX : X ∉ D) : p a X=0 := by
  unfold p
  have h : ¬ X ⊆ a := fun h => hX (hD ha h)
  simp [h]

lemma q_support (D : Family α) (hD : Hereditary D)
    {a : Finset α} (ha : a ∈ D) (X : Finset α) (hX : X ∉ D) : q a X=0 := by
  unfold q
  rw [p_support D hD ha X hX, mul_zero]

lemma eigen_positive (D A : Family α) (hD : Hereditary D) (hA : A ⊆ D)
    {a : Finset α} (ha : a ∈ A) (X : Finset α) :
    Frob.act (masked D (rawh (up A))) (q a) X =
      (cubeN α*(cubeN α-countUp (up A)))*q a X := by
  apply masked_eigen D _ _ _ (q_support D hD (hA ha))
  intro Y
  apply K_eigen
  intro T
  by_cases hu : T ∈ up A
  · simp [rawh,hu]
  · have hn : ¬ a ⊆ T := fun h => hu (mem_up.mpr ⟨a,ha,h⟩)
    rw [wt_q_zero hn, mul_zero, mul_zero]

lemma eigen_negative (D A B : Family α) (hD : Hereditary D) (hB : B ⊆ D)
    (hCross : Cross A B) {b : Finset α} (hb : b ∈ B) (X : Finset α) :
    Frob.act (masked D (rawh (up A))) (p b) X =
      (cubeN α*(-countUp (up A)))*p b X := by
  apply masked_eigen D _ _ _ (p_support D hD (hB hb))
  intro Y
  apply K_eigen
  intro T
  by_cases hu : T ∈ up A
  · obtain ⟨a,ha,hat⟩ := mem_up.mp hu
    obtain ⟨i,hi⟩ := hCross a ha b hb
    obtain ⟨hia,hib⟩ := Finset.mem_inter.mp hi
    rw [wt_p_zero hib (hat hia),mul_zero,mul_zero]
  · simp [rawh,hu]

lemma positive_up_count (A : Family α) (hA : A.Nonempty) : 0 < countUp (up A) := by
  obtain ⟨a,ha⟩ := hA
  have hu : (up A).Nonempty := ⟨Finset.univ,mem_up.mpr ⟨a,ha,Finset.subset_univ _⟩⟩
  unfold countUp
  exact_mod_cast hu.card_pos

lemma positive_complement_count (A B : Family α) (hB : B.Nonempty) (hC : Cross A B) :
    0 < cubeN α-countUp (up A) := by
  classical
  obtain ⟨b,hb⟩ := hB
  have hn : (∅ : Finset α) ∉ up A := by
    intro he
    obtain ⟨a,ha,hat⟩ := mem_up.mp he
    obtain ⟨i,hi⟩ := hC a ha b hb
    exact Finset.notMem_empty i (hat (Finset.mem_inter.mp hi).1)
  have hne : up A ≠ (Finset.univ : Family α) := by
    intro he
    apply hn
    rw [he]
    exact Finset.mem_univ _
  have hcard : (up A).card < Fintype.card (Finset α) := by
    rw [←Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
  unfold cubeN countUp
  exact sub_pos.mpr (by exact_mod_cast hcard)

/-- Rational form of the entire scalar cancellation/AM--GM step, including
the normalization of the Walsh matrix. -/
lemma product_from_raw (a b M N u : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hM : 0 ≤ M) (hN : 0 < N)
    (hu : 0 < u) (hv : 0 < N-u)
    (h : a*(N*(N-u))^2+b*(N*(-u))^2 ≤ 2*M*N^2*u*(N-u)) :
    a*b ≤ M^2 := by
  let x := a*(N-u)^2
  let y := b*u^2
  have hxy : x+y ≤ 2*M*u*(N-u) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hN 2)
    calc
      (x+y)*N^2 = a*(N*(N-u))^2+b*(N*(-u))^2 := by unfold x y; ring
      _ ≤ 2*M*N^2*u*(N-u) := h
      _ = (2*M*u*(N-u))*N^2 := by ring
  have hxy0 : 0 ≤ x+y := add_nonneg (mul_nonneg ha (sq_nonneg _))
    (mul_nonneg hb (sq_nonneg _))
  have hsq := pow_le_pow_left₀ hxy0 hxy 2
  have hg : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  refine le_of_mul_le_mul_right ?_ (show 0 < 4*u^2*(N-u)^2 by positivity)
  calc
    a*b*(4*u^2*(N-u)^2) = 4*x*y := by unfold x y; ring
    _ ≤ (x+y)^2 := hg
    _ ≤ (2*M*u*(N-u))^2 := hsq
    _ = M^2*(4*u^2*(N-u)^2) := by ring

theorem pair_product (D A B : Family α) (hD : Hereditary D)
    (hA : A ⊆ D) (hB : B ⊆ D) (hCross : Cross A B) :
    A.card*B.card ≤ (M D)^2 := by
  classical
  by_cases hnA : A.Nonempty
  · by_cases hnB : B.Nonempty
    · let U := up A
      let L := masked D (rawh U)
      let N : ℚ := cubeN α
      let u : ℚ := countUp U
      let a : ℚ := N*(N-u)
      let b : ℚ := N*(-u)
      let v₁ : {T : Finset α // T ∈ A} → Finset α → ℚ := fun i => q i.val
      let v₂ : {T : Finset α // T ∈ B} → Finset α → ℚ := fun i => p i.val
      have h₁ (i : {T : Finset α // T ∈ A}) (X : Finset α) :
          Frob.act L (v₁ i) X=a*v₁ i X := eigen_positive D A hD hA i.property X
      have h₂ (i : {T : Finset α // T ∈ B}) (X : Finset α) :
          Frob.act L (v₂ i) X=b*v₂ i X := eigen_negative D A B hD hB hCross i.property X
      have hN : 0 < N := cubeN_pos
      have hu : 0 < u := positive_up_count A hnA
      have hv : 0 < N-u := positive_complement_count A B hnB hCross
      have hab : a ≠ b := by
        have hpos : 0 < a := mul_pos hN hv
        have hneg : b < 0 := mul_neg_of_pos_of_neg hN (neg_neg_of_pos hu)
        exact ne_of_gt (hneg.trans hpos)
      have hI := independent_two L v₁ v₂ a b (q_independent A) (p_independent B) h₁ h₂ hab
      have hE (i : {T : Finset α // T∈A} ⊕ {T : Finset α // T∈B})
          (_hi : i ∈ Finset.univ) (X : Finset α) :
          Frob.act L (Sum.elim v₁ v₂ i) X=
            (Sum.elim (fun _ => a) (fun _ => b) i)*Sum.elim v₁ v₂ i X := by
        cases i with
        | inl j => exact h₁ j X
        | inr j => exact h₂ j X
      have hl := Frob.lower Finset.univ L (masked_symm D (rawh U))
        (Sum.elim v₁ v₂) (Sum.elim (fun _ => a) (fun _ => b)) hI hE
      have hl' : (A.card:ℚ)*a^2+(B.card:ℚ)*b^2 ≤ Frob.energy L := by
        simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
          Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] using hl
      have hh : (A.card:ℚ)*(N*(N-u))^2+(B.card:ℚ)*(N*(-u))^2 ≤
          2*(M D:ℚ)*N^2*u*(N-u) := hl'.trans (upper D U)
      have ht := product_from_raw (A.card:ℚ) (B.card:ℚ) (M D:ℚ) N u
        (by positivity) (by positivity) (by positivity) hN hu hv hh
      exact_mod_cast ht
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnB]
      simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnA]
    simp

theorem intersecting_card_le (D A : Family α) (hD : Hereditary D)
    (hA : A ⊆ D) (hI : Cross A A) : A.card ≤ M D := by
  have hp := pair_product D A A hD hA hA hI
  by_contra hn
  have hn' : M D < A.card := Nat.lt_of_not_ge hn
  have hstrict : (M D)^2 < A.card^2 := Nat.pow_lt_pow_left hn' (by decide)
  exact (not_lt_of_ge (by simpa only [pow_two] using hp)) hstrict

#print axioms pair_product
#print axioms intersecting_card_le

end BorgCross
