module

public import SignedOrbit

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators Matrix ComplexOrder
open Finset
set_option maxHeartbeats 3000000

theorem hadSign_zero (b:Fin 4):hadSign b 0=1 := by
  have h:∀b:Fin 4,hadSign b 0=1 := by decide +kernel
  exact h b

def sparseOrbitBlock {N T n:ℕ}
    (idx:Fin N×Fin 4→Fin T) (back:Fin T→Fin N×Fin 4)
    (fl:Fin T→Fin n→Fin T) (a:Fin T→Fin n→ℤ)
    (b:Fin 4) (i j:Fin N) : ℤ :=
  (if i=j then (n:ℤ)-1 else 0) -
    ∑ k:Fin n, if (back (fl (idx (i,0)) k)).1=j then
      hadSign b (back (fl (idx (i,0)) k)).2*a (idx (i,0)) k else 0

theorem orbitBlock_eq_sparse {N T n:ℕ}
    (idx:Fin N×Fin 4→Fin T) (back:Fin T→Fin N×Fin 4)
    (fl:Fin T→Fin n→Fin T) (a:Fin T→Fin n→ℤ)
    (hi:Function.Injective idx) (hb:∀ x,idx (back x)=x)
    (b:Fin 4) (i j:Fin N) :
    orbitIntBlock idx fl a b i j=sparseOrbitBlock idx back fl a b i j := by
  unfold orbitIntBlock neighborMat sparseOrbitBlock
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  · simp_rw [hi.eq_iff,Prod.mk.injEq]
    by_cases hij:i=j
    · simp [hij,eq_comm,hadSign_zero,mul_ite]
    · simp [hij]
  · simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have he (t:Fin 4):idx (j,t)=fl (idx (i,0)) k ↔ (j,t)=back (fl (idx (i,0)) k) := by
      nth_rw 1 [←hb (fl (idx (i,0)) k)]
      exact hi.eq_iff
    simp_rw [he]
    have hp (t:Fin 4):((j,t):Fin N×Fin 4)=back (fl (idx (i,0)) k) ↔
        j=(back (fl (idx (i,0)) k)).1 ∧ t=(back (fl (idx (i,0)) k)).2 := by
      constructor
      · intro h; exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
      · intro h; exact Prod.ext h.1 h.2
    simp_rw [hp]
    by_cases hj:j=(back (fl (idx (i,0)) k)).1
    · simp [hj,mul_ite]
    · simp [hj,Ne.symm hj]

def quotientBlock {N n:ℕ} (T:Fin N→Fin n→Fin N×Fin 4)
    (v:Fin N→Fin n→ℤ) (b:Fin 4) (i j:Fin N) : ℤ :=
  (if i=j then (n:ℤ)-1 else 0) -
    ∑ k:Fin n,if (T i k).1=j then hadSign b (T i k).2*v i k else 0

theorem orbitBlock_eq_quotient {N T n:ℕ}
    (idx:Fin N×Fin 4→Fin T) (back:Fin T→Fin N×Fin 4)
    (fl:Fin T→Fin n→Fin T) (a:Fin T→Fin n→ℤ)
    (hi:Function.Injective idx) (hb:∀ x,idx (back x)=x)
    (Q:Fin N→Fin n→Fin N×Fin 4) (v:Fin N→Fin n→ℤ)
    (hQ:∀i k,Q i k=back (fl (idx (i,0)) k))
    (hv:∀i k,v i k=a (idx (i,0)) k)
    (b:Fin 4) (i j:Fin N) :
    orbitIntBlock idx fl a b i j=quotientBlock Q v b i j := by
  rw [orbitBlock_eq_sparse idx back fl a hi hb]
  unfold sparseOrbitBlock quotientBlock
  simp_rw [hQ,hv]
end Pancake
