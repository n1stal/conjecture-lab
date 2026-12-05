module
public import WrongLimitBase
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Finset Set Filter
open scoped BigOperators Topology Classical

/-- Number of row indices whose cyclic center has index below k. -/
def cyclicCount (n j k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n+1) => i.val % (j+1) < k)).card

/-- Each full cycle of the row contributes one occurrence of each residue.
A final incomplete cycle contributes at most one more. -/
theorem cyclicCount_bounds (n j k : ℕ) (hk : k ≤ j+1) :
    ((n+1)/(j+1))*k ≤ cyclicCount n j k ∧
      cyclicCount n j k ≤ ((n+1)/(j+1)+1)*k := by
  classical
  let N := n+1
  let m := j+1
  let q := N/m
  have hN : 0 < N := by dsimp [N]; omega
  have hm : 0 < m := by dsimp [m]; omega
  change k ≤ m at hk
  let s : Finset (Fin N) := Finset.univ.filter (fun i => i.val % m < k)
  change q*k ≤ s.card ∧ s.card ≤ (q+1)*k
  have hq : m*q ≤ N := by
    dsimp [q]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self N m
  constructor
  · let t := (Finset.range q).product (Finset.range k)
    let f : ℕ × ℕ → Fin N :=
      fun p => ⟨(m*p.1+p.2)%N,Nat.mod_lt _ hN⟩
    have hparts : ∀ p ∈ t, p.1 < q ∧ p.2 < k := by
      intro p hp
      simpa [t, Finset.mem_product] using hp
    have hval : ∀ p ∈ t, (f p).val = m*p.1+p.2 := by
      intro p hp
      obtain ⟨hp1,hp2⟩ := hparts p hp
      have hlt : m*p.1+p.2 < m*(p.1+1) := by
        rw [Nat.mul_succ]
        omega
      have hle : m*(p.1+1) ≤ m*q := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mod_eq_of_lt (hlt.trans_le (hle.trans hq))
    have hmod : ∀ p ∈ t, (f p).val % m = p.2 := by
      intro p hp
      rw [hval p hp, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ((hparts p hp).2.trans_le hk)]
    have hdiv : ∀ p ∈ t, (f p).val / m = p.1 := by
      intro p hp
      rw [hval p hp, Nat.add_comm, Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt ((hparts p hp).2.trans_le hk), Nat.zero_add]
    have hmap : Set.MapsTo f (↑t : Set (ℕ × ℕ)) (↑s : Set (Fin N)) := by
      intro p hp
      change p ∈ t at hp
      change f p ∈ s
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmod p hp]
      exact (hparts p hp).2
    have hinj : Set.InjOn f (↑t : Set (ℕ × ℕ)) := by
      intro p hp r hr he
      change p ∈ t at hp
      change r ∈ t at hr
      apply Prod.ext
      · rw [← hdiv p hp, ← hdiv r hr, he]
      · rw [← hmod p hp, ← hmod r hr, he]
    simpa [t, Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj
  · let t := (Finset.range (q+1)).product (Finset.range k)
    let f : Fin N → ℕ × ℕ := fun i => (i.val/m,i.val%m)
    have hmap : Set.MapsTo f (↑s : Set (Fin N)) (↑t : Set (ℕ × ℕ)) := by
      intro i hi
      change i ∈ s at hi
      have hr : i.val % m < k := by simpa [s] using hi
      have hd : i.val / m ≤ q := Nat.div_le_div_right i.isLt.le
      change (i.val/m,i.val%m) ∈ (Finset.range (q+1)).product (Finset.range k)
      rw [Finset.product_eq_sprod]
      exact Finset.mk_mem_product
        (Finset.mem_range.mpr (show i.val/m < q+1 by omega)) (Finset.mem_range.mpr hr)
    have hinj : Set.InjOn f (↑s : Set (Fin N)) := by
      intro i _hi l _hl he
      have h1 : i.val/m = l.val/m := congrArg Prod.fst he
      have h2 : i.val%m = l.val%m := congrArg Prod.snd he
      apply Fin.ext
      calc
        i.val = i.val%m+m*(i.val/m) := (Nat.mod_add_div _ _).symm
        _ = l.val%m+m*(l.val/m) := by rw [h1,h2]
        _ = l.val := Nat.mod_add_div _ _
    simpa [t, Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj

end TuranErdos1980
