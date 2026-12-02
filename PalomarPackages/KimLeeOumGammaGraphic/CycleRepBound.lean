module
public import CycleMaximum
public import PivotNormal
@[expose] public section
namespace GammaDelta
open Matrix Finset
open scoped BigOperators
noncomputable section

theorem represented_cycle_bound {K Γ:Type*}[Field K][Fintype K][AddCommGroup Γ]
    {n:ℕ}{g:CycleVertex n→Γ}(hg:Function.Injective g)
    (hrep:Represented K (CycleVertex n) (cycleFeasible g)) : n+3≤Fintype.card K+1 := by
  obtain ⟨A,hs,hP⟩:=represented_normal hrep (feasible_empty hg)
  have hpattern:principalPattern A (n+1) := by
    constructor
    · intro S hS
      exact (hP S).mp (feasible_maximum hg S hS)
    · intro S hS
      by_contra hn
      exact infeasible_above_maximum g S hS ((hP S).mpr hn)
  simpa using principal_pattern_bound A (n+1) (by simp) hs hpattern

/-- For every larger finite abelian group there is a nonrepresentable
Γ-labelled ordinary cycle, not merely an abstract delta-matroid. -/
theorem cycle_obstruction {K Γ:Type*}[Field K][Fintype K][AddCommGroup Γ][Fintype Γ]
    (h:Fintype.card K+1<Fintype.card Γ) :
    ∃ n:ℕ,∃ g:CycleVertex n≃Γ, ¬Represented K (CycleVertex n) (cycleFeasible g) := by
  have hk:2≤Fintype.card K:=Fintype.one_lt_card
  have hn:3≤Fintype.card Γ:=by omega
  let n:=Fintype.card Γ-3
  let g:CycleVertex n≃Γ:=Fintype.equivOfCardEq (by simp [n];omega)
  refine ⟨n,g,?_⟩
  intro hrep
  have hb:=represented_cycle_bound g.injective hrep
  dsimp [n] at hb
  omega

theorem group_card_bound {K Γ:Type*}[Field K][Fintype K][AddCommGroup Γ][Fintype Γ]
    (h:∀ (n:ℕ)(g:CycleVertex n≃Γ), Represented K (CycleVertex n) (cycleFeasible g)):
    Fintype.card Γ≤Fintype.card K+1 := by
  by_contra hneg
  obtain ⟨n,g,hn⟩:=cycle_obstruction (K:=K) (Γ:=Γ) (by omega)
  exact hn (h n g)

theorem powers_bound {p k l:ℕ}(hp:2≤p)(hl:1≤l)(h:p^k≤p^l+1):k≤l := by
  by_contra hneg
  have hkl:l+1≤k:=by omega
  have h1:p^(l+1)≤p^k:=Nat.pow_le_pow_right (by omega) hkl
  have h2:p≤p^l:=by
    simpa using Nat.pow_le_pow_right (by omega : 0<p) hl
  rw [pow_succ] at h1
  have h3:2*p^l≤p^l*p:=by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ hp
  omega

/-- Missing implication in KLO Conjecture 1.9 once prior Theorem 1.7
has identified the group and field as having same-prime power sizes. -/
theorem missing_power_necessity {K Γ:Type*}[Field K][Fintype K][AddCommGroup Γ][Fintype Γ]
    {p k l:ℕ}(hp:2≤p)(hl:1≤l)
    (hΓ:Fintype.card Γ=p^k)(hK:Fintype.card K=p^l)
    (h:∀ (n:ℕ)(g:CycleVertex n≃Γ), Represented K (CycleVertex n) (cycleFeasible g)):
    k≤l := by
  apply powers_bound hp hl
  rw [←hΓ,←hK]
  exact group_card_bound h

#print axioms cycle_obstruction
#print axioms missing_power_necessity
end
end GammaDelta
