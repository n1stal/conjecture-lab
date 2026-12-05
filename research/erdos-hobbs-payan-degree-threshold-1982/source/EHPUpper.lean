module
public import EHPUpperLaw
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ErdosHobbsPayan1982
open Finset
open scoped Classical
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
variable {G : SimpleGraph α}

noncomputable def iterLaw (G:SimpleGraph α)(h:IntersectingMaxCliques G) : ℕ→CliqueLaw G
  | 0 => initialLaw G
  | j+1 => triLaw (iterLaw G h j) h

/-- If every two inclusion-maximal cliques intersect, the order to the
fourth power is at most the seventh power of maximum closed degree. -/
theorem order_pow_four_le_degree_pow_seven (G:SimpleGraph α)(D:ℕ)
    (hd:∀v,(closedNbr G v).card≤D)
    (h:IntersectingMaxCliques G) :
    Fintype.card α^4≤D^7 := by
  classical
  by_contra H
  let n : ℝ := Fintype.card α
  let d : ℝ := D
  have hn : 0<n := by dsimp [n]; positivity
  have hd0 : 0≤d := by dsimp [d]; positivity
  have Hpow : d^7<n^4 := by
    dsimp [d,n]
    exact_mod_cast (Nat.lt_of_not_ge H)
  let a : ℝ := d/n
  let th : ℝ := d^3*a^4
  have ha : 0≤a := div_nonneg hd0 hn.le
  have hth0 : 0≤th := by dsimp [th]; positivity
  have hth : th<1 := by
    calc
      th = d^7/n^4 := by
        dsimp [th,a]
        rw [div_pow]
        ring
      _ < 1 := (div_lt_one (by positivity : 0<n^4)).mpr Hpow
  have hinit : spread (iterLaw G h 0)≤a := spread_initial D hd
  have hstep : ∀j, spread (iterLaw G h (j+1))^2≤d^3*(spread (iterLaw G h j))^6 := by
    intro j
    exact spread_contract _ h D hd
  have hbound : ∀j,spread (iterLaw G h j)≤a ∧
      (spread (iterLaw G h j))^2≤th^j*a^2 := by
    intro j
    induction j with
    | zero =>
      exact ⟨hinit,by simpa using (pow_le_pow_left₀ (spread_nonneg _) hinit 2)⟩
    | succ j ih =>
      obtain ⟨h1,h2⟩:=ih
      let p := spread (iterLaw G h j)
      have hp : 0≤p := spread_nonneg _
      have hpa : p≤a := h1
      have hpow4 := pow_le_pow_left₀ hp hpa 4
      have hcon : spread (iterLaw G h (j+1))^2≤th*p^2 := calc
        _ ≤ d^3*p^6 := hstep j
        _ = d^3*p^4*p^2 := by ring
        _ ≤ d^3*a^4*p^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 (by positivity)) (by positivity)
        _ = _ := rfl
      have hnext2 : spread (iterLaw G h (j+1))^2≤th^(j+1)*a^2 := calc
        _ ≤ th*p^2 := hcon
        _ ≤ th*(th^j*a^2) := mul_le_mul_of_nonneg_left h2 hth0
        _ = _ := by rw [pow_succ]; ring
      have hthpow : th^(j+1)≤1 := pow_le_one₀ hth0 hth.le
      have hnext : spread (iterLaw G h (j+1))≤a := by
        apply (sq_le_sq₀ (spread_nonneg _) ha).mp
        exact hnext2.trans ((mul_le_mul_of_nonneg_right hthpow (sq_nonneg _)).trans_eq (one_mul _))
      exact ⟨hnext,hnext2⟩
  have ha' : 0<a := by
    have hlow : 1/n≤spread (iterLaw G h 0) := spread_lower _
    exact (by positivity : 0<(1:ℝ)/n).trans_le (hlow.trans hinit)
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (x:=(1/n)^2/a^2) (y:=th)
    (by positivity) hth
  have hlt : th^j*a^2<(1/n)^2 := (lt_div_iff₀ (sq_pos_of_pos ha')).mp hj
  have hlow : 1/n≤spread (iterLaw G h j) := spread_lower _
  have hlowsq := pow_le_pow_left₀ (by positivity : 0≤1/n) hlow 2
  exact (not_lt_of_ge (hlowsq.trans (hbound j).2)) hlt

/-- Complement form: a strict improvement of the power in the 1982
sufficient minimum-degree bound, expressed without fractional powers. -/
theorem has_disjoint_max_independent_of_degree (G:SimpleGraph α)(D:ℕ)
    (hd:∀v,(closedNbr Gᶜ v).card≤D)
    (hlarge:D^7<Fintype.card α^4) :
    ∃A B:Finset α,MaxIndependent G A ∧ MaxIndependent G B ∧ Disjoint A B := by
  classical
  by_contra hnone
  have h : IntersectingMaxCliques Gᶜ := by
    intro A B hA hB
    by_contra hdis
    have he : A∩B=∅ := Finset.not_nonempty_iff_eq_empty.mp hdis
    exact hnone ⟨A,B,maxClique_compl_iff.mp hA,maxClique_compl_iff.mp hB,
      Finset.disjoint_iff_inter_eq_empty.mpr he⟩
  exact (not_lt_of_ge (order_pow_four_le_degree_pow_seven Gᶜ D hd h)) hlarge

#print axioms order_pow_four_le_degree_pow_seven
#print axioms has_disjoint_max_independent_of_degree

end ErdosHobbsPayan1982
