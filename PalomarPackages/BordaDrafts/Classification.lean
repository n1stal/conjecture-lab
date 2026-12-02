module
public import Borda

@[expose] public section

namespace Borda.Draft
open Finset
variable {n m : Nat} (D : Borda.Draft n m)

/-- The four adversarial witness implications, expressed in turn positions. -/
structure Tests : Prop where
  live : ∀ i, (D.bundle i).Nonempty
  small : ∀ i j, (D.bundle i).card = 1 → (D.bundle j).card ≤ 2
  solo : ∀ i j p t, D.bundle i = {p} → t ∈ D.bundle j → t < p →
    2 ≤ (D.bundle j).card → False
  pair : ∀ i j p q t, D.bundle i = {p,q} → p < q → t ∈ D.bundle j → t < p →
    2 ≤ (D.bundle j).card → p+q ≤ m

/-- Two permutations. If the second occurrence is at q, the first must
be no later than m-q (zero-based positions). -/
def EvenShape : Prop :=
  ∀ i, ∃ p q : Nat, D.bundle i = {p,q} ∧ p < n ∧ n ≤ q ∧ p+q ≤ m

/-- A singleton starts; the other agents appear once in the rest of the
first round, then in exactly the reverse order. -/
def OddShape : Prop :=
  (∃ i, D.bundle i = {0}) ∧ ∀ i, D.bundle i = {0} ∨
    ∃ p q : Nat, D.bundle i = {p,q} ∧ 0 < p ∧ p < n ∧ n ≤ q ∧ p+q = m

private theorem each_eq {a b : Fin n → Nat} (hle : ∀ i, a i ≤ b i)
    (hs : ∑ i, a i = ∑ i, b i) (i : Fin n) : a i = b i := by
  by_contra h
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
    ⟨i, mem_univ i, lt_of_le_of_ne (hle i) h⟩
  omega

private theorem pairwise : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint D.bundle :=
  fun i _ j _ hij => D.disjoint i j hij

private theorem cards : ∑ i, (D.bundle i).card = m := by
  rw [← card_biUnion (pairwise D), D.cover, card_range]

private theorem sums : ∑ i, ∑ t ∈ D.bundle i, t = ∑ t ∈ range m, t := by
  rw [← sum_biUnion (pairwise D), D.cover]

private theorem exists_owner {t : Nat} (ht : t < m) : ∃ i, t ∈ D.bundle i := by
  have h := mem_range.mpr ht
  rw [← D.cover, mem_biUnion] at h
  obtain ⟨i, _, hit⟩ := h
  exact ⟨i, hit⟩

private theorem unique_owner {i j : Fin n} {t : Nat} (hi : t ∈ D.bundle i)
    (hj : t ∈ D.bundle j) : i = j := by
  by_contra ne
  exact disjoint_left.mp (D.disjoint i j ne) hi hj

private theorem two_sorted {s : Finset Nat} (h : s.card = 2) :
    ∃ p q, s = {p,q} ∧ p < q := by
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.mp h
  rcases Nat.lt_or_gt_of_ne hxy with hh | hh
  · exact ⟨x, y, hs, hh⟩
  · exact ⟨y, x, hs.trans (Finset.pair_comm _ _), hh⟩

private theorem count_even (w : D.Tests) (hm : m = 2*n) :
    ∀ i, (D.bundle i).card = 2 := by
  by_cases h : ∃ i, (D.bundle i).card = 1
  · obtain ⟨i, hi⟩ := h
    apply each_eq (a := fun j => (D.bundle j).card) (b := fun _ => 2)
      (fun j => w.small i j hi)
    simpa [cards D, Nat.mul_comm] using hm
  · intro j
    symm
    apply each_eq (a := fun _ => 2) (b := fun j => (D.bundle j).card) _ _ j
    · intro i
      have hpos := card_pos.mpr (w.live i)
      have hne : (D.bundle i).card ≠ 1 := fun e => h ⟨i, e⟩
      omega
    · simp [cards D, hm, Nat.mul_comm]

private theorem even_pos {i : Fin n} {p q : Nat} (hp : D.bundle i = {p,q}) (hpq : p < q)
    (hc : ∀ j, (D.bundle j).card = 2) (w : D.Tests) : p+q ≤ m := by
  have hq : q < m := D.turn_lt (i := i) (by simp [hp])
  by_cases h : p = 0
  · omega
  · obtain ⟨j,hj⟩ := exists_owner D (t := 0) (by omega)
    exact w.pair i j p q 0 hp hpq hj (by omega) (hc j).ge

private theorem back_half
    (hfirst : ∀ i, ∃ t, t < n ∧ t ∈ D.bundle i ∧ ∀ s ∈ D.bundle i, t ≤ s)
    {i : Fin n} {p q : Nat} (hp : p ∈ D.bundle i) (hq : q ∈ D.bundle i) (hpq : p < q) :
    n ≤ q := by
  classical
  choose t htn htm htmin using hfirst
  let f : Fin n → Fin n := fun i => ⟨t i,htn i⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hh : t a = t b := congrArg Fin.val hab
    exact unique_owner D (htm a) (hh ▸ htm b)
  by_contra! h
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hinj ⟨q,h⟩
  have he : t j = q := congrArg Fin.val hj
  have ji : j = i := unique_owner D (htm j) (he ▸ hq)
  subst j
  have := htmin i p hp
  omega

theorem classify_even (w : D.Tests) (hm : m = 2*n) : D.EvenShape := by
  have hc := count_even D w hm
  have prep : ∀ i, ∃ p q : Nat, D.bundle i = {p,q} ∧ p < q ∧ p+q ≤ m := by
    intro i
    obtain ⟨p,q,hp,hpq⟩ := two_sorted (hc i)
    exact ⟨p,q,hp,hpq,even_pos D hp hpq hc w⟩
  have hf : ∀ i, ∃ t, t < n ∧ t ∈ D.bundle i ∧ ∀ s ∈ D.bundle i, t ≤ s := by
    intro i
    obtain ⟨p,q,hp,hpq,hb⟩ := prep i
    refine ⟨p, by omega, by simp [hp], ?_⟩
    intro s hs
    simp only [hp,mem_insert,mem_singleton] at hs
    omega
  intro i
  obtain ⟨p,q,hp,hpq,hb⟩ := prep i
  exact ⟨p,q,hp,by omega,back_half D hf (i := i) (p := p) (by simp [hp]) (by simp [hp]) hpq,hb⟩

private theorem sum_except (i : Fin n) (v c : Nat) :
    (∑ j : Fin n, if j=i then v else c) = (n-1)*c+v := by
  classical
  rw [← sum_erase_add univ (fun j : Fin n => if j=i then v else c) (mem_univ i)]
  have he : ∀ j ∈ univ.erase i, (if j=i then v else c) = c := by
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [sum_congr rfl he]
  simp [Finset.card_erase_of_mem]

private theorem count_odd (w : D.Tests) (hm : m+1 = 2*n) :
    ∃ a : Fin n, (D.bundle a).card = 1 ∧ ∀ j, j ≠ a → (D.bundle j).card = 2 := by
  classical
  have hex : ∃ i, (D.bundle i).card = 1 := by
    by_contra! h
    have hh := sum_le_sum (s := (univ : Finset (Fin n))) (f := fun _ => 2)
      (g := fun j => (D.bundle j).card) (by
        intro j _
        have := card_pos.mpr (w.live j)
        have := h j
        omega)
    simp [cards D] at hh
    omega
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,ha,?_⟩
  have hall : ∀ j, (D.bundle j).card ≤ (if j=a then 1 else 2) := by
    intro j
    split
    · next h => subst j; exact ha.le
    · exact w.small a j ha
  have heq : ∑ j, (D.bundle j).card = ∑ j : Fin n, if j=a then 1 else 2 := by
    rw [cards D,sum_except]
    omega
  intro j hj
  simpa [hj] using each_eq hall heq j

theorem classify_odd (w : D.Tests) (hn : 3 ≤ n) (hm : m+1 = 2*n) : D.OddShape := by
  classical
  obtain ⟨a,ha,hothers⟩ := count_odd D w hm
  obtain ⟨s,hs⟩ := card_eq_one.mp ha
  have hs0 : s = 0 := by
    by_contra hnz
    obtain ⟨j,hj⟩ := exists_owner D (t := 0) (by omega)
    have hja : j ≠ a := by
      intro e
      subst j
      simp only [hs, mem_singleton] at hj
      exact hnz hj.symm
    exact w.solo a j s 0 hs hj (by omega) (hothers j hja).ge
  subst s
  obtain ⟨b,hb⟩ := exists_owner D (t := 1) (by omega)
  have hba : b ≠ a := by
    intro e
    subst b
    simp [hs] at hb
  have prep : ∀ i, i ≠ a → ∃ p q : Nat,
      D.bundle i = {p,q} ∧ p < q ∧ 0 < p ∧ p+q ≤ m := by
    intro i hi
    obtain ⟨p,q,hp,hpq⟩ := two_sorted (hothers i hi)
    have hzero : p ≠ 0 := by
      intro h
      subst p
      exact hi (unique_owner D (i:=i) (j:=a) (t:=0) (by simp [hp]) (by simp [hs]))
    have hq : q < m := D.turn_lt (i := i) (by simp [hp])
    refine ⟨p,q,hp,hpq,by omega,?_⟩
    by_cases h1 : p ≤ 1
    · omega
    · exact w.pair i b p q 1 hp hpq hb (by omega) (hothers b hba).ge
  let sumPos := fun i : Fin n => ∑ t ∈ D.bundle i, t
  have hsum : ∀ i, sumPos i ≤ (if i=a then 0 else m) := by
    intro i
    by_cases e : i=a
    · subst i; simp [sumPos, hs]
    · obtain ⟨p,q,hp,hpq,_,hle⟩ := prep i e
      simpa [sumPos,hp,hpq.ne,e] using hle
  have htotal : ∑ i, sumPos i = ∑ j : Fin n, if j=a then 0 else m := by
    change (∑ i, ∑ t ∈ D.bundle i, t) = _
    rw [sums D, sum_except, Nat.add_zero]
    have hhalf : m-1 = (n-1)*2 := by omega
    have he := sum_range_id_mul_two m
    rw [hhalf, ← Nat.mul_assoc, Nat.mul_comm m (n-1)] at he
    omega
  have hf : ∀ i, ∃ t, t < n ∧ t ∈ D.bundle i ∧ ∀ u ∈ D.bundle i, t ≤ u := by
    intro i
    by_cases e : i=a
    · subst i
      exact ⟨0,by omega,by simp [hs],fun _ _ => Nat.zero_le _⟩
    · obtain ⟨p,q,hp,hpq,_,hb⟩ := prep i e
      refine ⟨p,by omega,by simp [hp],?_⟩
      intro u hu
      simp only [hp,mem_insert,mem_singleton] at hu
      omega
  refine ⟨⟨a,hs⟩,?_⟩
  intro i
  by_cases e : i = a
  · exact Or.inl (e ▸ hs)
  · right
    obtain ⟨p,q,hp,hpq,hp0,hb⟩ := prep i e
    have heq := each_eq hsum htotal i
    refine ⟨p,q,hp,hp0,by omega,back_half D hf (i := i) (p := p) (by simp [hp]) (by simp [hp]) hpq,?_⟩
    simpa [sumPos,hp,hpq.ne,e] using heq

end Borda.Draft

