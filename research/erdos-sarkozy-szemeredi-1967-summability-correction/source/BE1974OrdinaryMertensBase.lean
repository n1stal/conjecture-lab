module
public import BE1974EulerBase
public import BE1974Base
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 500000

/-- A telescoping upper bound for inverse squares beyond the lower cutoff. -/
theorem square_inverse_Icc_tail (T y : ℕ) (hT:0<T) (hy:T≤y) :
    (∑n∈Icc (T+1) y,((n:ℝ)^2)⁻¹) ≤ (T:ℝ)⁻¹-(y:ℝ)⁻¹ := by
  induction y,hy using Nat.le_induction with
  | base =>
    have he : Icc (T+1) T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have := Finset.mem_Icc.mp hn
      omega
    simp
  | succ y hy ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hyR : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
    have hstep : (((y+1:ℕ):ℝ)^2)⁻¹ ≤ (y:ℝ)⁻¹-(((y+1:ℕ):ℝ))⁻¹ := by
      push_cast
      field_simp [hyR.ne',show (y:ℝ)+1 ≠ 0 by positivity]
      nlinarith
    linarith

theorem square_inverse_sum_tail (T:ℕ) (hT:0<T) (P:Finset ℕ)
    (hP:∀p∈P,T<p) : ∑ p∈P,((p:ℝ)^2)⁻¹≤(T:ℝ)⁻¹ := by
  classical
  let y:=max T (P.sup id)
  have hy : T≤y := le_max_left _ _
  have hsub : P⊆Icc (T+1) y := by
    intro p hp
    apply Finset.mem_Icc.mpr
    have hu : p≤P.sup id := Finset.le_sup (f:=id) hp
    exact ⟨by have := hP p hp; omega,hu.trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑n∈Icc (T+1) y,((n:ℝ)^2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    _ ≤ (T:ℝ)⁻¹-(y:ℝ)⁻¹ := square_inverse_Icc_tail T y hT hy
    _ ≤ _ := sub_le_self _ (by positivity)

lemma allPrimeSet_mem {X p : ℕ} (h:p∈allPrimeSet X) : p.Prime ∧ p≤X :=
  ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).2⟩

lemma prime_log_nonneg {p:ℕ} (hp:p.Prime) : 0≤Real.log (p:ℝ) :=
  Real.log_nonneg (by exact_mod_cast hp.one_le)

/-- Counting multiples in the finite interval and using prime factorization. -/
theorem prime_log_mass_le (X:ℕ) (hX:0<X) :
    (∑ p∈allPrimeSet X,Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log (X:ℝ) := by
  classical
  let P:=allPrimeSet X
  let I:=Icc 1 X
  have hXR : (0:ℝ)<X := by exact_mod_cast hX
  have hfloor (p:ℕ) (hp:p∈P) : (X:ℝ)/(2*(p:ℝ))≤((X/p:ℕ):ℝ) := by
    have hp' := allPrimeSet_mem hp
    have hq : 1≤X/p := (Nat.one_le_div_iff hp'.1.pos).mpr hp'.2
    have hm : p≤p*(X/p) := by simpa using Nat.mul_le_mul_left p hq
    have hrem : X%p<p := Nat.mod_lt _ hp'.1.pos
    have he := Nat.mod_add_div X p
    have hu : X≤2*(p*(X/p)) := by omega
    have hpR : (0:ℝ)<p := by exact_mod_cast hp'.1.pos
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(p:ℝ))).2
    have huR : (X:ℝ)≤2*((p:ℝ)*((X/p:ℕ):ℝ)) := by exact_mod_cast hu
    convert huR using 1 <;> ring
  have hcount (p:ℕ) : (I.filter (fun m=>p∣m)).card=X/p := by
    have he : I=Ioc 0 X := by
      ext m
      simp only [I,Finset.mem_Icc,Finset.mem_Ioc]
      omega
    rw [he,Nat.Ioc_filter_dvd_card_eq_div]
  have hsum : ∑ p∈P,Real.log (p:ℝ)*((X/p:ℕ):ℝ) =
      ∑m∈I, ∑p∈P.filter (fun p=>p∣m),Real.log (p:ℝ) := by
    calc
      _ = ∑p∈P, ∑m∈I, if p∣m then Real.log (p:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [←Finset.sum_filter,Finset.sum_const,hcount,nsmul_eq_mul,mul_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.sum_filter]
  have hinner (m:ℕ) (hm:m∈I) : (∑p∈P.filter (fun p=>p∣m),Real.log (p:ℝ))≤Real.log (X:ℝ) := by
    have hm' : m∈Icc 1 X := hm
    have hm0 : 0<m := by have := (mem_Icc.mp hm').1; omega
    have he : P.filter (fun p=>p∣m)=m.primeFactors := by
      ext p
      constructor
      · intro hp
        exact (allPrimeSet_mem (mem_filter.mp hp).1).1.mem_primeFactors
          (mem_filter.mp hp).2 hm0.ne'
      · intro hp
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
            (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hm').2⟩,
            Nat.prime_of_mem_primeFactors hp⟩,Nat.dvd_of_mem_primeFactors hp⟩
    rw [he,←Real.log_prod (fun p hp=>by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    have hpd : (∏p∈m.primeFactors,p)∣m := Nat.prod_primeFactors_dvd m
    have hpn : 0<(∏p∈m.primeFactors,p) := Finset.prod_pos (fun p hp=>Nat.pos_of_mem_primeFactors hp)
    rw [←Nat.cast_prod]
    apply Real.log_le_log (by exact_mod_cast hpn)
    exact_mod_cast (Nat.le_of_dvd hm0 hpd).trans (mem_Icc.mp hm').2
  have hcard : I.card=X := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hbound : (X:ℝ)/2*(∑p∈P,Real.log (p:ℝ)/(p:ℝ))≤(X:ℝ)*Real.log (X:ℝ) := by
    calc
      _ = ∑p∈P, Real.log (p:ℝ)*((X:ℝ)/(2*(p:ℝ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast (allPrimeSet_mem hp).1.ne_zero
        field_simp [hpR] <;> ring
      _ ≤ ∑p∈P,Real.log (p:ℝ)*((X/p:ℕ):ℝ) := Finset.sum_le_sum (fun p hp=>
        mul_le_mul_of_nonneg_left (hfloor p hp) (prime_log_nonneg (allPrimeSet_mem hp).1))
      _ = _ := hsum
      _ ≤ ∑m∈I,Real.log (X:ℝ) := Finset.sum_le_sum hinner
      _ = _ := by rw [Finset.sum_const,hcard,nsmul_eq_mul]
  change (∑p∈P,Real.log (p:ℝ)/(p:ℝ))≤2*Real.log (X:ℝ)
  by_contra h
  have hu := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show (0:ℝ)<(X:ℝ)/2 by positivity)
  nlinarith only [hbound,hu]

end BenkoskiErdos1974
