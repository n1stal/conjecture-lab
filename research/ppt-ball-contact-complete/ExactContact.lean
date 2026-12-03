import ContactOrbit
open Matrix Finset Complex Filter
open scoped Topology ComplexOrder ComplexConjugate BigOperators Matrix.Norms.Elementwise
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {m n:ℕ}
local notation "M" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ

theorem normalized_hole_purity {K:Type*} [Fintype K] [DecidableEq K] {q:K→ℂ}
    (hq:linf q q=1) (hd:1<(Fintype.card K:ℝ)) :
    purity (((Fintype.card K:ℝ)-1)⁻¹ • rayHole q)=((Fintype.card K:ℝ)-1)⁻¹ := by
  have h2 : rayHole q*rayHole q=rayHole q := (hole_kill_matrix (hole_hermitian q) (hole_null hq)).1
  have ht : (rayHole q).trace=(Fintype.card K:ℂ)-1 := by simp [rayHole,trace_sub,trace_dyad,hq]
  simp only [purity,smul_mul_assoc,mul_smul_comm,h2,trace_smul,Complex.smul_re,ht,
    Complex.sub_re,Complex.natCast_re,Complex.one_re,smul_eq_mul]
  rw [inv_mul_cancel₀ (sub_pos.mpr hd).ne',mul_one]

/-- All and only product-complement points attain the sharp separable-ball
purity in the closure of *ordinary* PPT entangled states. Both local dimensions
are arbitrary integers at least three. No assumption on the approaching ranks. -/
theorem PPT_entangled_GurvitsBarnum_contact_exact (hm:3≤m) (hn:3≤n) (X0:M) :
    (X0∈closure {X:M | PPTEntangled X} ∧ purity X0=(((m*n:ℕ):ℝ)-1)⁻¹) ↔
    ∃(x:Fin m→ℂ) (y:Fin n→ℂ),
      (∑p:Fin m×Fin n,normSq (x p.1*y p.2))=1 ∧
      X0=(((m*n:ℕ):ℝ)-1)⁻¹ • (1-dyad (prodVec x y) (prodVec x y)) := by
  have hd : 1<((m*n:ℕ):ℝ) := by exact_mod_cast (show 1<m*n by nlinarith)
  let : Nonempty (Fin m×Fin n):=⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  constructor
  · intro h;obtain ⟨q,hq,⟨x,y,rfl⟩,eq⟩:=contact_necessity hd h.1 h.2
    exact ⟨x,y,normsum_of_unit_linf _ hq,eq⟩
  · rintro ⟨x,y,hq,rfl⟩
    have hu:linf (prodVec x y) (prodVec x y)=1:=unit_linf_of_normsum (prodVec x y) hq
    refine ⟨closure_mono (fun X h=>strictPPTEntangled.ordinary h) (product_hole_closure hm hn hu ⟨x,y,rfl⟩),?_⟩
    simpa [rayHole,Fintype.card_prod] using normalized_hole_purity hu (by simpa using hd)

/-- Exact same contact locus when both the density and its physical partial
transpose are required to stay strictly positive throughout the approach. -/
theorem strict_PPT_entangled_GurvitsBarnum_contact_exact (hm:3≤m) (hn:3≤n) (X0:M) :
    (X0∈closure {X:M | strictPPTEntangled X} ∧ purity X0=(((m*n:ℕ):ℝ)-1)⁻¹) ↔
    ∃(x:Fin m→ℂ) (y:Fin n→ℂ), (∑p:Fin m×Fin n,normSq (x p.1*y p.2))=1 ∧
      X0=(((m*n:ℕ):ℝ)-1)⁻¹ • (1-dyad (prodVec x y) (prodVec x y)) := by
  constructor
  · intro h;exact (PPT_entangled_GurvitsBarnum_contact_exact hm hn X0).mp
      ⟨closure_mono (fun X h=>strictPPTEntangled.ordinary h) h.1,h.2⟩
  · intro h;obtain ⟨x,y,hq,rfl⟩:=h
    have hu:linf (prodVec x y) (prodVec x y)=1:=unit_linf_of_normsum (prodVec x y) hq
    refine ⟨product_hole_closure hm hn hu ⟨x,y,rfl⟩,?_⟩
    exact ((PPT_entangled_GurvitsBarnum_contact_exact hm hn _).mpr ⟨x,y,hq,rfl⟩).2

#print axioms entangled_hole_psd_neighborhood
#print axioms PPT_entangled_GurvitsBarnum_contact_exact
#print axioms strict_PPT_entangled_GurvitsBarnum_contact_exact
end
end PPTBoundary
