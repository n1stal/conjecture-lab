module
public import PairFactor

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem linf_conj (u v:J→ℂ) : conj (linf u v)=linf v u := by
  simp [linf,dotProduct,map_sum,Pi.star_apply,mul_comm]

theorem pure_pair_trace_zero {H : Matrix J J ℂ} {u v : J→ℂ}
    (h : modulusPair H u v) (ht : H.trace=0) (hu : u≠0) (hv : v≠0) :
    linf u v=0 ∧ ∃ s:ℂ, normSq s=1 ∧ (H=s • dyad u v ∨ H=s • dyad v u) := by
  have uu:=linf_self_ne_zero u hu
  let u0 := (linf u u)⁻¹ • u
  have hu0 : linf u u0=1 := by simp [u0,uu]
  let k := linf v u0
  by_cases hd : ∀ y, linf v y = k*linf u y
  · exfalso
    have he := form_pair_dependent h hu0 hd
    have hh : ses H u0 u0=0 := by
      rw [he,trace_smul,trace_dyad,smul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_right uu
    have hk : k=0 := by
      have hz : normSq k=0 := by simpa [hh,hu0,k] using (h u0).symm
      simpa using hz
    have hz := hd v
    rw [hk,zero_mul] at hz
    exact linf_self_ne_zero v hv hz
  · push Not at hd; obtain ⟨y,hy⟩ := hd
    let d := linf v y - k*linf u y
    have hd : d≠0 := sub_ne_zero.mpr hy
    let f := d⁻¹ • (y-(linf u y) • u0)
    have hf : linf u f=0 := by simp [f,hu0]
    have hfv : linf v f=1 := by
      simp only [f,linf_smul,linf_sub]; change d⁻¹ * (linf v y - linf u y*k)=1
      rw [mul_comm (linf u y) k]; exact inv_mul_cancel₀ hd
    let e:=u0 - k • f
    have heu : linf u e=1 := by simp [e,hu0,hf]
    have hev : linf v e=0 := by simp [e,hfv,k]
    obtain ⟨s,hs,ho⟩ := form_pair_independent h heu hev hf hfv
    refine ⟨?_,s,hs,ho⟩
    have hn : s≠0 := by intro hh; simp [hh] at hs
    rcases ho with h1|h1
    · rw [h1,trace_smul,trace_dyad,smul_eq_mul] at ht
      have z:linf v u=0 := (mul_eq_zero.mp ht).resolve_left hn
      rw [← linf_conj,z,map_zero]
    · rw [h1,trace_smul,trace_dyad,smul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left hn

theorem pure_pair_zero_l {H:Matrix J J ℂ} {v:J→ℂ} (h:modulusPair H 0 v) : H=0 := by
  apply zero_form_of_vanishing; intro y; simpa [linf] using h y
theorem pure_pair_zero_r {H:Matrix J J ℂ} {u:J→ℂ} (h:modulusPair H u 0) : H=0 := by
  apply zero_form_of_vanishing; intro y; simpa [linf] using h y

#print axioms pure_pair_trace_zero
end
end PPTBoundary

