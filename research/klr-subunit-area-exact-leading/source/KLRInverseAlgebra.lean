module
public import KLRPolynomialBase
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset
open scoped BigOperators Classical

private theorem fiberMonic {P : Polynomial ℂ} {w : ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree = n) (hn : 0 < n) :
    IsMonicOfDegree (P - C w) n := by
  have hmon : IsMonicOfDegree P n := ⟨hd,hP⟩
  rw [sub_eq_add_neg]
  exact hmon.add_right (by simpa using hn)

/-- Membership in the actual finite inverse fibre, at any value. -/
theorem mem_fiberRoots {P : Polynomial ℂ} {w : ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree = n) (hn : 0 < n) {x : ℂ} :
    x ∈ fiberRoots P w ↔ P.eval x = w := by
  have hq : P - C w ≠ 0 := (fiberMonic (w := w) hP hd hn).monic.ne_zero
  simp only [fiberRoots,Multiset.mem_toFinset,Polynomial.mem_roots hq,
    Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,sub_eq_zero]

/-- The actual fibre of a regular value has exactly n distinct roots. -/
theorem fiberRoots_reg_card {P : Polynomial ℂ} {w : ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree = n) (hn : 0 < n)
    (hreg : RegularValue P w) : (fiberRoots P w).card = n := by
  classical
  let q := P - C w
  have hqmon : IsMonicOfDegree q n := fiberMonic hP hd hn
  have hq : q ≠ 0 := hqmon.monic.ne_zero
  have hder : q.derivative = P.derivative := by simp [q]
  have hval (x : ℂ) : q.eval x = P.eval x - w := by simp [q]
  have hnodup : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [Polynomial.count_roots]
    by_contra h
    have hlt : 1 < q.rootMultiplicity x := Nat.lt_of_not_ge h
    obtain ⟨h1,h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hq).mp hlt
    have h1' : q.eval x = 0 := h1
    have h2' : q.derivative.eval x = 0 := h2
    rw [hval,sub_eq_zero] at h1'
    rw [hder] at h2'
    exact hreg x h1' h2'
  change q.roots.toFinset.card = n
  rw [Multiset.toFinset_card_of_nodup hnodup,
    ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hqmon.natDegree_eq]

/-- A regular value of a monic complex degree-n polynomial has n distinct
actual preimages. This is also the barycentric reciprocal derivative identity
at any value different from the polynomial's value at zero. -/
theorem inverse_fiber {P : Polynomial ℂ} {w : ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree = n) (hn : 0 < n)
    (hreg : ∀ z, P.eval z = w → P.derivative.eval z ≠ 0)
    (hc : P.eval 0 ≠ w) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ i, P.eval (z i) = w) ∧
      (∀ x, P.eval x = w → ∃ i, z i = x) ∧
      (∑ i, (z i * P.derivative.eval (z i))⁻¹) = -(P.eval 0 - w)⁻¹ := by
  classical
  let q := P - C w
  have hqmon : IsMonicOfDegree q n := fiberMonic hP hd hn
  have hq : q ≠ 0 := hqmon.monic.ne_zero
  have hder : q.derivative = P.derivative := by simp [q]
  have hval (x : ℂ) : q.eval x = P.eval x - w := by simp [q]
  let S : Finset ℂ := fiberRoots P w
  have hSc : S.card = n := fiberRoots_reg_card hP hd hn hreg
  let e : S ≃ Fin n := Finset.equivFinOfCardEq hSc
  let z : Fin n → ℂ := fun i => (e.symm i).val
  have hz : Function.Injective z := Subtype.val_injective.comp e.symm.injective
  have hS (x : ℂ) : x ∈ S ↔ q.eval x = 0 := by
    change x ∈ fiberRoots P w ↔ q.eval x = 0
    rw [mem_fiberRoots hP hd hn,hval,sub_eq_zero]
  have hzq (i : Fin n) : q.eval (z i) = 0 := (hS (z i)).mp (e.symm i).property
  have hzP (i : Fin n) : P.eval (z i) = w := by
    have hi := hzq i
    rwa [hval,sub_eq_zero] at hi
  have hall (x : ℂ) (hx : P.eval x = w) : ∃ i, z i = x := by
    have hmem : x ∈ S := (hS x).mpr (by rw [hval,hx,sub_self])
    refine ⟨e ⟨x,hmem⟩,?_⟩
    change (e.symm (e ⟨x,hmem⟩)).val = x
    rw [e.symm_apply_apply]
  refine ⟨z,hz,hzP,hall,?_⟩
  let N := Lagrange.nodal (univ : Finset (Fin n)) z
  have hN : IsMonicOfDegree N n := ⟨by simp [N], Lagrange.nodal_monic⟩
  have hqN : q = N := by
    have hdeg := hqmon.natDegree_sub_lt hn.ne' hN
    have hroot (i : Fin n) : (q - N).eval (z i) = 0 := by
      rw [Polynomial.eval_sub,hzq]
      have hi : N.eval (z i) = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
      rw [hi,sub_zero]
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (q-N) hz hroot (by simpa using hdeg))
  have hq0 : q.eval 0 ≠ 0 := by rw [hval]; exact sub_ne_zero.mpr hc
  have hz0 (i : Fin n) : (0 : ℂ) ≠ z i := by
    intro hi
    exact hq0 (hi.symm ▸ hzq i)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hlag := Lagrange.eval_interpolate_not_at_node
    (s := (univ : Finset (Fin n))) (v := z) (x := (0 : ℂ))
    (1 : Fin n → ℂ) (fun i _ => hz0 i)
  rw [Lagrange.interpolate_one hz.injOn Finset.univ_nonempty, Polynomial.eval_one] at hlag
  have hterm (i : Fin n) :
      Lagrange.nodalWeight univ z i * (0-z i)⁻¹ * (1 : Fin n → ℂ) i =
        -(z i * P.derivative.eval (z i))⁻¹ := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)]
    change (N.derivative.eval (z i))⁻¹ * (0-z i)⁻¹ * (1 : Fin n → ℂ) i = _
    rw [← hqN,hder]
    simp only [zero_sub,inv_neg,Pi.one_apply,mul_one]
    have hi0 : z i ≠ 0 := (hz0 i).symm
    have hid : P.derivative.eval (z i) ≠ 0 := hreg _ (hzP i)
    field_simp [hi0,hid] <;> ring
  simp_rw [hterm, Finset.sum_neg_distrib] at hlag
  change (1 : ℂ) = N.eval 0 * -(∑ i, (z i * P.derivative.eval (z i))⁻¹) at hlag
  rw [← hqN] at hlag
  have hres : (∑ i, (z i * P.derivative.eval (z i))⁻¹) = -(q.eval 0)⁻¹ := by
    apply mul_left_cancel₀ hq0
    rw [mul_neg,mul_inv_cancel₀ hq0]
    calc
      q.eval 0 * (∑ i, (z i * P.derivative.eval (z i))⁻¹) =
          -(q.eval 0 * -(∑ i, (z i * P.derivative.eval (z i))⁻¹)) := by ring
      _ = -1 := congrArg Neg.neg hlag.symm
  simpa only [hval] using hres

/-- Barycentric identity summed directly over the actual finite inverse roots. -/
theorem fiber_sum_inverse {P : Polynomial ℂ} {w : ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree = n) (hn : 0 < n)
    (hreg : RegularValue P w) (hc : P.eval 0 ≠ w) :
    (∑ z ∈ fiberRoots P w, (z * P.derivative.eval z)⁻¹) =
      -(P.eval 0 - w)⁻¹ := by
  classical
  obtain ⟨z,hz,hzP,hall,hi⟩ := inverse_fiber hP hd hn hreg hc
  have hS : (Finset.univ : Finset (Fin n)).image z = fiberRoots P w := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,mem_fiberRoots hP hd hn]
    exact ⟨fun ⟨i,he⟩ => he ▸ hzP i, hall x⟩
  rw [← hS, Finset.sum_image hz.injOn]
  exact hi

#print axioms inverse_fiber
#print axioms fiberRoots_reg_card
#print axioms fiber_sum_inverse
end KLR2025
