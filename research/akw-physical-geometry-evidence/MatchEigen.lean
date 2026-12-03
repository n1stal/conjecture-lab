module
public import PureSpectrum
@[expose] public section
open Finset Matrix Polynomial
open scoped Kronecker ComplexConjugate ComplexOrder
namespace HildebrandPhysical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma roots_prod_family {α : Type*} [Fintype α] (f : α → ℂ) :
    (∏ i, (X-C (f i))).roots = Finset.univ.val.map f := by
  have h := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using h

theorem match_factors {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ)
    (he : (∏ i, (X-C (f i))) = ∏ i, (X-C (g i))) :
    ∃ e : α ≃ β, ∀ i, g (e i) = f i := by
  classical
  have hm := congrArg Polynomial.roots he
  simp only [roots_prod_family] at hm
  have hcard (z : ℂ) : Fintype.card {i // f i=z} = Fintype.card {j // g j=z} := by
    have hc := congrArg (Multiset.count z) hm
    simpa only [Multiset.count_map,← Finset.filter_val,← Finset.card_def,
      ← Fintype.card_subtype,eq_comm (a:=z)] using hc
  let e (z : ℂ) := Fintype.equivOfCardEq (hcard z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

def rawSlots {m k : ℕ} (s : Fin m → ℝ) :
    ((Fin m × Fin m) ⊕ Fin k) → ℝ := Sum.elim (pairWeight s) (fun _ => 0)

lemma raw_product {m k : ℕ} (s : Fin m → ℝ) :
    (∏ p : ((Fin m×Fin m) ⊕ Fin k), (X-C ((rawSlots s p : ℝ):ℂ))) =
    X^k * ∏ p : Fin m×Fin m, (X-C ((pairWeight s p : ℝ):ℂ)) := by
  rw [Fintype.prod_sum_type]
  simp [rawSlots,mul_comm]

theorem pure_eigenvalues {m n : ℕ} (hd : m≤n) (B : Matrix (Fin n) (Fin m) ℂ) :
    ∃ s : Fin m → ℝ, (∀ i,0≤s i) ∧
    ∃ e : ((Fin m×Fin m) ⊕ Fin (m*(n-m))) ≃ (Fin m×Fin n),
      ∀ p, (pure_pt_hermitian B).eigenvalues (e p) = rawSlots s p := by
  obtain ⟨s,hs,h⟩ := pure_pt_characteristic B (by simpa using hd)
  rw [(pure_pt_hermitian B).charpoly_eq] at h
  simp only [Fintype.card_prod,Fintype.card_fin,← Nat.mul_sub] at h
  obtain ⟨e,he⟩ := match_factors (fun p => ((rawSlots (k:=m*(n-m)) s p : ℝ):ℂ))
    (fun i => ((pure_pt_hermitian B).eigenvalues i : ℂ)) ((raw_product s).trans h.symm)
  exact ⟨s,hs,e,fun p => Complex.ofReal_injective (he p)⟩

theorem realize_eigenvalues {m n : ℕ} (hd : m≤n) (s : Fin m → ℝ) :
    ∃ (B : Matrix (Fin n) (Fin m) ℂ)
      (e : ((Fin m×Fin m) ⊕ Fin (m*(n-m))) ≃ (Fin m×Fin n)),
      ∀ p, (pure_pt_hermitian B).eigenvalues (e p) = rawSlots s p := by
  let B := diagAmp hd s
  have h := diagAmp_characteristic hd s
  rw [(pure_pt_hermitian B).charpoly_eq] at h
  obtain ⟨e,he⟩ := match_factors (fun p => ((rawSlots (k:=m*(n-m)) s p : ℝ):ℂ))
    (fun i => ((pure_pt_hermitian B).eigenvalues i : ℂ)) ((raw_product s).trans h.symm)
  exact ⟨B,e,fun p => Complex.ofReal_injective (he p)⟩

end
end HildebrandPhysical
