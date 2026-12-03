module
public import QubitBoundaryReduction
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
open Matrix Finset Complex PPTBoundary
open scoped Topology ComplexOrder ComplexConjugate Matrix.Norms.Elementwise
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]

theorem spectral_room [Nonempty K] {X:Matrix K K ℂ} (Xpd:X.PosDef) (f:Finset K):
    ∃ δ:ℝ,0<δ ∧ ∀p,0≤p→p≤δ→(X-p • coordinateP f).PosSemidef:=by
  let h:=Xpd.posSemidef
  let e:=h.isHermitian.eigenvalues
  obtain ⟨i,_,hi⟩:=Set.exists_min_image (Set.univ:Set K) e Set.finite_univ Set.univ_nonempty
  have hp:0<e i:=Xpd.eigenvalues_pos i
  refine ⟨e i,hp,fun p pp pd=>reserve_keeps_psd h p pp f ?_⟩
  intro j hj
  exact False.elim ((not_lt_of_ge (pd.trans (hi j (Set.mem_univ _)))) hj)

theorem coord_one_ray (a:A) (b:B):coordinateP {(a,b)} =
    prodRay (fun i=>if i=a then 1 else 0) (fun j=>if j=b then 1 else 0):=by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hi:i=a <;> by_cases hk:k=b <;> by_cases hj:j=a <;> by_cases hl:l=b <;>
    simp_all [coordinateP,Matrix.diagonal_apply,prodRay,prodKet,Matrix.vecMulVec,Prod.ext_iff] <;> grind
theorem coord_one_sep (a:A) (b:B):Separable (coordinateP {(a,b)}):=by
  rw [coord_one_ray]
  refine ⟨1,fun _=>1,fun _ i=>if i=a then 1 else 0,fun _ j=>if j=b then 1 else 0,fun _=>zero_le_one,?_⟩
  simp
theorem pt_sub_coord (X:Matrix (A×B) (A×B) ℂ) (a:A) (b:B) (p:ℝ):
  HildebrandPhysical.pt (X-p • coordinateP {(a,b)})=HildebrandPhysical.pt X-p • coordinateP {(a,b)}:=by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hi:i=a <;> by_cases hk:k=b <;> by_cases hj:j=a <;> by_cases hl:l=b <;>
    simp_all [HildebrandPhysical.pt,coordinateP,Matrix.diagonal_apply,Prod.ext_iff,Matrix.smul_apply] <;> grind
/-- Reduction of arbitrary actual PPT entanglement to a singular physical face by
removing the largest feasible amount of one product ray. The removed amount is
controlled by the input's diagonal onto that very ray. -/
theorem first_physical_singular_reduction (X:Matrix (A×B) (A×B) ℂ) (a:A) (b:B)
   (hx:X.PosSemidef) (hpt:(HildebrandPhysical.pt X).PosSemidef) (hne:¬Separable X):
   ∃p:ℝ,0≤p ∧ p≤(X (a,b) (a,b)).re ∧
   let Y:=X-p •coordinateP {(a,b)}
   Y.PosSemidef ∧ (HildebrandPhysical.pt Y).PosSemidef ∧ ¬Separable Y ∧
   (¬Y.PosDef ∨ ¬(HildebrandPhysical.pt Y).PosDef):=by
  let :Nonempty (A×B):=⟨(a,b)⟩
  let P:=coordinateP {(a,b)}
  let S:Set ℝ:={p|0≤p ∧ (X-p •P).PosSemidef ∧ (HildebrandPhysical.pt X-p •P).PosSemidef}
  have hz: (0:ℝ)∈S:=by simpa [S] using And.intro hx hpt
  have hc:IsClosed S:=by
    change IsClosed (({p:ℝ|0≤p})∩(({p:ℝ|(X-p •P).PosSemidef})∩{p:ℝ|(HildebrandPhysical.pt X-p •P).PosSemidef}))
    exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_setOfPred_posSemidef.preimage (continuous_const.sub (continuous_id.smul continuous_const))).inter
        (isClosed_setOfPred_posSemidef.preimage (continuous_const.sub (continuous_id.smul continuous_const))))
  have ub: ∀p∈S,p≤(X (a,b) (a,b)).re:=by
    intro p h
    obtain ⟨_,ps,_⟩:=h
    have d:=(Complex.nonneg_iff.mp (ps.diag_nonneg (i:=(a,b)))).1
    simpa [P,coordinateP,Matrix.smul_apply,sub_nonneg] using d
  let p:=sSup S
  have bd:BddAbove S:=⟨_,ub⟩
  have pm:p∈S:=hc.csSup_mem ⟨0,hz⟩ bd
  have pu:=ub p pm
  obtain ⟨p0,ph,pt⟩:=pm
  refine ⟨p,p0,pu,ph,by rwa [pt_sub_coord],?_,?_⟩
  · intro hy;apply hne
    have hh:=two_sep_add hy (sep_smul p p0 (coord_one_sep a b))
    simpa only [sub_add_cancel] using hh
  · rw [pt_sub_coord]
    by_contra! g
    obtain ⟨d,hd,de⟩:=spectral_room g.1 {(a,b)}
    obtain ⟨f,hf,fe⟩:=spectral_room g.2 {(a,b)}
    let q:=min d f
    have q0:0<q:=lt_min hd hf
    have h1:=de q q0.le (min_le_left _ _)
    have h2:=fe q q0.le (min_le_right _ _)
    have z:p+q∈S:=by
      refine ⟨add_nonneg p0 q0.le,?_,?_⟩
      · simpa only [add_smul,sub_sub] using h1
      · simpa only [add_smul,sub_sub] using h2
    have := le_csSup bd z
    change p+q≤p at this;linarith
#print axioms first_physical_singular_reduction
end
end QubitCollar
