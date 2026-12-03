module
public import EntangledHole

@[expose] public section
open Matrix Finset Complex Filter
open scoped Topology ComplexOrder ComplexConjugate BigOperators Matrix.Norms.Elementwise
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem pt_prod_dyad (x:A→ℂ) (y:B→ℂ) :
    HildebrandPhysical.pt (dyad (prodVec x y) (prodVec x y))=
      dyad (prodVec (star x) y) (prodVec (star x) y) := by
  ext ⟨i,a⟩ ⟨j,b⟩; simp [HildebrandPhysical.pt,prodVec,dyad_apply];ring
theorem pt_sep {X:Matrix (A×B) (A×B) ℂ} (h:Separable X) : Separable (HildebrandPhysical.pt X) := by
  obtain ⟨N,w,x,y,hw,h⟩:=h
  refine ⟨N,w,fun i=>star (x i),y,hw,?_⟩
  ext p r; rw [h]
  simp only [HildebrandPhysical.pt,Matrix.sum_apply,Matrix.smul_apply]
  apply sum_congr rfl;intro i _
  have hh:=congrFun (congrFun (pt_prod_dyad (x i) (y i)) p) r
  exact congrArg (fun z:ℂ=>w i • z) hh
theorem pt_invol (X:Matrix (A×B) (A×B) ℂ) : HildebrandPhysical.pt (HildebrandPhysical.pt X)=X := rfl
theorem pt_trace (X:Matrix (A×B) (A×B) ℂ) : (HildebrandPhysical.pt X).trace=X.trace := rfl
theorem pt_cont_pos : Continuous (HildebrandPhysical.pt (ι:=A) (κ:=B)) := by
  apply continuous_pi;intro p;apply continuous_pi;intro r
  change Continuous (fun X:Matrix (A×B) (A×B) ℂ=>X (r.1,p.2) (p.1,r.2));fun_prop
theorem pt_one_sub (X:Matrix (A×B) (A×B) ℂ) : HildebrandPhysical.pt (1-X)=1-HildebrandPhysical.pt X := by
  ext ⟨i,a⟩ ⟨j,b⟩; simp [HildebrandPhysical.pt,Matrix.one_apply,Prod.mk.injEq,eq_comm]
theorem pos_smul_sep {X:Matrix (A×B) (A×B) ℂ} {c:ℝ} (hc:0≤c) (h:Separable X) : Separable (c • X) := by
  obtain ⟨N,w,x,y,hw,h⟩:=h
  refine ⟨N,fun i=>c*w i,x,y,fun i=>mul_nonneg hc (hw i),?_⟩
  rw [h,Finset.smul_sum];simp [smul_smul]

theorem unit_linf_of_normsum {K:Type*} [Fintype K] (q:K→ℂ) (h:(∑i,normSq (q i))=1) : linf q q=1 := by
  apply Complex.ext
  · simpa [linf,dotProduct,Pi.star_apply,Complex.normSq_apply,Complex.mul_re] using h
  · simp [linf,dotProduct,Pi.star_apply,Complex.mul_im,mul_comm]
theorem normsum_of_unit_linf {K:Type*} [Fintype K] (q:K→ℂ) (h:linf q q=1) : (∑i,normSq (q i))=1 := by
  simpa [linf,dotProduct,Pi.star_apply,Complex.normSq_apply,Complex.mul_re] using congrArg Complex.re h

variable {m n:ℕ}
local notation "M" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ
theorem physical_pt_preserves_entanglement {X:M} (h:PPTEntangled X) : PPTEntangled (HildebrandPhysical.pt X) :=
  ⟨h.1,h.2.2.1,h.2.1,fun hs=>h.2.2.2 (pt_sep hs)⟩

theorem any_limit_rayHole_isProduct [Nonempty (Fin m×Fin n)] {c:ℝ} (hc:0<c) {q:Fin m×Fin n→ℂ}
    (hq:linf q q=1) (X:ℕ→M) (hx:Tendsto X atTop (𝓝 (c⁻¹ • rayHole q)))
    (hp:∀i,(X i).PosSemidef) (hn:∀i,¬Separable (X i)) : isProduct q := by
  by_contra he
  apply entangled_hole_not_entangled_limit hq he (fun i=>c • X i)
  · simpa [smul_smul,mul_inv_cancel₀ hc.ne'] using ((tendsto_const_nhds (x:=c)).smul hx)
  · intro i;exact (hp i).smul hc.le
  · intro i hi;apply hn i;simpa [smul_smul,inv_mul_cancel₀ hc.ne'] using pos_smul_sep (inv_nonneg.mpr hc.le) hi

theorem contact_necessity [Nonempty (Fin m×Fin n)] (hd:1<((m*n:ℕ):ℝ)) {X0:M}
    (hlim:X0∈closure {X:M | PPTEntangled X}) (hp:purity X0=(((m*n:ℕ):ℝ)-1)⁻¹) :
    ∃q:Fin m×Fin n→ℂ,linf q q=1 ∧ isProduct q ∧
        X0=(((m*n:ℕ):ℝ)-1)⁻¹ • rayHole q := by
  let : FirstCountableTopology M := inferInstanceAs (FirstCountableTopology ((Fin m×Fin n)→(Fin m×Fin n)→ℂ))
  obtain ⟨X,h,hx⟩:=mem_closure_iff_seq_limit.mp hlim
  obtain ⟨q,hn,hsh⟩:=contact_pure_or_transpose_hole hd hx hp h
  have hq:=unit_linf_of_normsum q hn
  rcases hsh with hsh|hsh
  · refine ⟨q,hq,?_,hsh⟩
    rw [hsh] at hx
    exact any_limit_rayHole_isProduct (sub_pos.mpr hd) hq X hx (fun i=>(h i).2.1) (fun i=>(h i).2.2.2)
  · let Z:=fun i=>HildebrandPhysical.pt (X i)
    have zp (i):PPTEntangled (Z i):=physical_pt_preserves_entanglement (h i)
    have h0:HildebrandPhysical.pt X0=(((m*n:ℕ):ℝ)-1)⁻¹ • rayHole q := by
      rw [hsh];change (((m*n:ℕ):ℝ)-1)⁻¹ • HildebrandPhysical.pt (1-HildebrandPhysical.pt (dyad q q))=_
      rw [pt_one_sub,pt_invol];rfl
    have hz:Tendsto Z atTop (𝓝 ((((m*n:ℕ):ℝ)-1)⁻¹ • rayHole q)) := h0 ▸ (pt_cont_pos.tendsto X0).comp hx
    obtain ⟨x,y,eq⟩:=any_limit_rayHole_isProduct (sub_pos.mpr hd) hq Z hz (fun i=>(zp i).2.1)
      (fun i=>(zp i).2.2.2)
    let q':=prodVec (star x) y
    have hp':HildebrandPhysical.pt (dyad q q)=dyad q' q' := by rw [eq,pt_prod_dyad]
    have hunit:linf q' q'=1 := by
      rw [←trace_dyad,←hp',pt_trace,trace_dyad,hq]
    exact ⟨q',hunit,⟨_,_,rfl⟩,by rw [hsh,hp'];rfl⟩
#print axioms contact_necessity
end
end PPTBoundary
