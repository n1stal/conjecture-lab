module
public import ClarisseSharpness

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

/-- The equality Werner state, given as an actual physical density matrix. -/
def wernerFour:Mat (Fin 4) (Fin 4):=(1/14:ℝ) •
  ((1:Mat (Fin 4) (Fin 4))-(1/2:ℝ) •(HildebrandPhysical.swap (ι:=Fin 4)))

theorem swapFour_hermitian:(HildebrandPhysical.swap (ι:=Fin 4)).IsHermitian:=by
  ext p q
  have e:p=q.swap↔q=p.swap:=by constructor <;> intro h <;> rw [h] <;> simp
  simp [Matrix.conjTranspose_apply,HildebrandPhysical.swap,e,Complex.star_def]
theorem swapFour_square:(HildebrandPhysical.swap (ι:=Fin 4))*HildebrandPhysical.swap=1:=by
  ext p q
  rw [HildebrandPhysical.swap_mul]
  simp [HildebrandPhysical.swap,Matrix.one_apply,eq_comm]
theorem wernerFour_psd:wernerFour.PosSemidef:=by
  let T:Mat (Fin 4) (Fin 4):=1-HildebrandPhysical.swap
  have hT:T.IsHermitian:=Matrix.isHermitian_one.sub swapFour_hermitian
  have sq:Tᴴ*T=(2:ℝ) •T:=by
    rw [hT.eq,two_smul]
    unfold T
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,swapFour_square]
    abel
  have eq:wernerFour=(1/28:ℝ) •(1:Mat (Fin 4) (Fin 4))+(1/56:ℝ) •(Tᴴ*T):=by
    rw [sq]
    ext p q
    simp [wernerFour,T,Complex.real_smul]
    push_cast
    ring
  rw [eq]
  exact ((Matrix.PosSemidef.one (n:=Fin 4×Fin 4) (R:=ℂ)).smul (by norm_num :0≤(1/28:ℝ))).add
    ((Matrix.posSemidef_conjTranspose_mul_self T).smul (by norm_num :0≤(1/56:ℝ)))
theorem swapFour_trace:(HildebrandPhysical.swap (ι:=Fin 4)).trace=4:=by
  change (∑p:Fin 4×Fin 4,if p=p.swap then (1:ℂ) else 0)=4
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk,Prod.mk.injEq]
  have e (i j:Fin 4):(i=j ∧ j=i)↔i=j:=⟨fun h=>h.1,fun h=>⟨h,h.symm⟩⟩
  simp_rw [e]
  simp
theorem wernerFour_trace:wernerFour.trace=1:=by
  unfold wernerFour
  rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,Matrix.trace_smul,swapFour_trace]
  norm_num [Complex.real_smul]

theorem pt_swapFour:HildebrandPhysical.pt (HildebrandPhysical.swap (ι:=Fin 4))=
    (4:ℝ) •dyad maxEntFour maxEntFour:=by
  ext p q
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  have two:conj (2:ℂ)=2:=by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  by_cases h:i=j <;> by_cases g:k=l <;>
    simp [HildebrandPhysical.pt,HildebrandPhysical.swap,maxEntFour,diagVec,dyad_apply,h,g,Prod.mk.injEq,
      Eq.comm,Complex.real_smul,map_div₀,two] <;> norm_num [two]

theorem wernerFour_pt:HildebrandPhysical.pt wernerFour=(1/14:ℝ) •sharpW:=by
  ext p q
  have h:=congrArg (fun X:Mat (Fin 4) (Fin 4)=>X p q) pt_swapFour
  unfold sharpW wernerFour
  simp only [HildebrandPhysical.pt,Matrix.smul_apply,Matrix.sub_apply]
  have e:((1:Mat (Fin 4) (Fin 4)) (q.1,p.2) (p.1,q.2))=((1:Mat (Fin 4) (Fin 4)) p q):=by
    change HildebrandPhysical.pt (1:Mat (Fin 4) (Fin 4)) p q=_
    rw [pt_one]
  rw [e]
  change (HildebrandPhysical.swap (ι:=Fin 4)) (q.1,p.2) (p.1,q.2)=(4:ℝ) •dyad maxEntFour maxEntFour p q at h
  rw [h]
  simp [Complex.real_smul]
  push_cast
  ring
theorem wernerFour_eigen:HildebrandPhysical.pt wernerFour*ᵥmaxEntFour=
    (-1/14:ℂ) •maxEntFour:=by
  rw [wernerFour_pt,Matrix.smul_mulVec,sharpW,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dyad_mulVec_eq]
  change (1/14:ℝ) •(maxEntFour-(2:ℝ) •(linf maxEntFour maxEntFour •maxEntFour))=_
  rw [linf_mass,maxEntFour_mass]
  ext p
  simp [Complex.real_smul]
  push_cast
  ring
theorem wernerFour_twoBP (z:Fin 4×Fin 4→ℂ)(hz:rankK 2 z):
    0≤(ses (HildebrandPhysical.pt wernerFour) z z).re:=by
  have e:(ses (HildebrandPhysical.pt wernerFour) z z).re=
      (1/14:ℝ)*(ses sharpW z z).re:=by
    rw [wernerFour_pt]
    unfold ses
    rw [Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]
  rw [e]
  exact mul_nonneg (by norm_num) (sharpW_nonneg hz)

/-- Equality at -1/14 does not imply one-copy distillability.
This makes no assertion about the several-copy problem. -/
theorem one_copy_equality_counterexample:
    ∃rho:Mat (Fin 4) (Fin 4),rho.PosSemidef∧rho.trace=1∧
      ∃u:Fin 4×Fin 4→ℂ,mass u=1∧HildebrandPhysical.pt rho*ᵥu=(-1/14:ℂ) •u∧
        ∀z:Fin 4×Fin 4→ℂ,rankK 2 z→0≤(ses (HildebrandPhysical.pt rho) z z).re:=by
  exact ⟨wernerFour,wernerFour_psd,wernerFour_trace,maxEntFour,maxEntFour_mass,
    wernerFour_eigen,wernerFour_twoBP⟩

#print axioms one_copy_equality_counterexample
end
end ClarisseK2

