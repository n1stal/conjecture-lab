module

public import Actual23
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section


/-! Direct source grading and complex Hodge--Riemann obstruction.
The graded pieces are the images of the actual homogeneous symmetric
polynomials under the actual quotient map. -/
namespace AbdallahMcDaniel
open MvPolynomial Finset
open scoped BigOperators

lemma E_hom (i : Fin 3) : ((E i).1 : Ambient).IsHomogeneous (i.val+1) := by
  fin_cases i
  · change ((E 0).1 : Ambient).IsHomogeneous 1
    rw [E0_val]
    exact ((isHomogeneous_X ℚ (0:Fin 3)).add (isHomogeneous_X ℚ 1)).add (isHomogeneous_X ℚ 2)
  · change ((E 1).1 : Ambient).IsHomogeneous 2
    rw [E1_val]
    exact (((isHomogeneous_X ℚ (0:Fin 3)).mul (isHomogeneous_X ℚ 1)).add
      ((isHomogeneous_X ℚ (0:Fin 3)).mul (isHomogeneous_X ℚ 2))).add
      ((isHomogeneous_X ℚ (1:Fin 3)).mul (isHomogeneous_X ℚ 2))
  · change ((E 2).1 : Ambient).IsHomogeneous 3
    rw [E2_val]
    exact ((isHomogeneous_X ℚ (0:Fin 3)).mul (isHomogeneous_X ℚ 1)).mul (isHomogeneous_X ℚ 2)

lemma gen_hom (i : Fin 3) : ((gen i).1 : Ambient).IsHomogeneous (2*(i.val+1)) := by
  rw [gen_is_source]
  exact (E_hom i).aeval _ (fun j => by simpa using (isHomogeneous_X ℚ j).pow 2)

lemma symmetric_linear_eq (p : Sym) (hp : (p.1:Ambient).IsHomogeneous 1) :
    ∃ c : ℚ, p=c • E 0 := by
  have hmem : p.1 ∈ Submodule.span ℚ (Set.range (MvPolynomial.X : Fin 3 → Ambient)) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact hp
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  let ev (i : Fin 3) : Ambient →ₐ[ℚ] ℚ := MvPolynomial.aeval (fun j : Fin 3 => if j=i then 1 else 0)
  have hev (i : Fin 3) : ev i p.1=c i := by
    rw [←hc]
    simp [ev,map_sum]
  have all_eq (i : Fin 3) : c i=c 0 := by
    have hs := p.property (Equiv.swap i 0)
    have h := congrArg (ev 0) hs
    have hcomp : (fun j : Fin 3 => if j=0 then (1:ℚ) else 0) ∘ Equiv.swap i 0 =
        (fun j : Fin 3 => if j=i then 1 else 0) := by
      funext j
      have hiff : Equiv.swap i 0 j=0 ↔ j=i := by
        constructor
        · intro hj
          have hh := congrArg (Equiv.swap i 0) hj
          simpa using hh
        · intro hj
          simp [hj]
      simp [Function.comp_apply,hiff]
    change MvPolynomial.aeval _ (MvPolynomial.rename _ p.1) = ev 0 p.1 at h
    rw [MvPolynomial.aeval_rename,hcomp] at h
    change ev i p.1=ev 0 p.1 at h
    rw [hev,hev] at h
    exact h
  refine ⟨c 0,?_⟩
  apply Subtype.ext
  rw [←hc]
  change (∑ i, c i • (MvPolynomial.X i:Ambient)) = c 0 • (E 0).1
  simp_rw [all_eq]
  rw [← Finset.smul_sum, ← MvPolynomial.esymm_one]
  rfl

lemma source_linear_kills_witness {ℓ : A23} (hℓ : ℓ ∈ sourceGrade 1) :
    ℓ*witness=0 := by
  obtain ⟨p,hp,rfl⟩:=(mem_sourceGrade 1 ℓ).mp hℓ
  obtain ⟨c,rfl⟩:=symmetric_linear_eq p hp
  change (c • e 0)*witness=0
  rw [smul_mul_assoc,e0_witness,smul_zero]

lemma source_witness_degree : witness∈sourceGrade 3 := by
  refine (mem_sourceGrade 3 witness).mpr ⟨E 0*E 1-4*E 2,?_,?_⟩
  · change (((E 0).1:Ambient)*(E 1).1-4*(E 2).1).IsHomogeneous 3
    have hmul : ((E 0).1*(E 1).1 : Ambient).IsHomogeneous 3 := (E_hom 0).mul (E_hom 1)
    have h4 : (4*(E 2).1 : Ambient).IsHomogeneous 3 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ →+* Ambient) 4]
      exact (E_hom 2).C_mul 4
    exact hmul.sub h4
  · simp [witness,e,map_ofNat]

/-- For any orientation and any linear form, the actual quotient A(2,3)
fails the exact complex HRR definition, at the odd primitive degree 3.
Source Eq. (1.2) gives socle d=6; the stronger statement allows every d≥6. -/
theorem source_complex_HRR_false (d : ℕ) (hd : 6≤d)
    (integral : sourceGrade d ≃ₗ[ℚ] ℚ) (ℓ : A23) (hℓ : ℓ∈sourceGrade 1) :
    ¬SourceComplexHRR d integral ℓ hℓ := by
  intro h
  have hbot := (h 3 (by omega)).1 (by decide)
  have hw : witness∈sourcePrimitive d 3 ℓ := by
    apply (mem_sourcePrimitive _ _ _ _).mpr
    refine ⟨source_witness_degree,?_⟩
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-2*3+1≠0)
    rw [hj,pow_succ,mul_assoc,source_linear_kills_witness hℓ,mul_zero]
  rw [hbot,Submodule.mem_bot] at hw
  exact witness_nonzero hw

#print axioms gen_hom
#print axioms source_complex_HRR_false
end AbdallahMcDaniel
