module
public import AUValid
public import AUCodeImpossible
public import AUFlatCode
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F:Type u}[hF:Field F][hFinite:Finite F]{n m k:ℕ}

def auMatrixRepresentable (X:Submodule F (Fin n→F))(k m:ℕ):Prop:=
  ∃ C:Submodule F (Matrix (Fin n) (Fin m) F),∀U,matrixCodeRank C U=m*auRank X k U

def auVectorRepresentableAt (X:Submodule F (Fin n→F))(k m:ℕ):Prop:=
  ∃ (K:Type)(hK:Field K),letI _hField:Field K:=hK
  ∃ (hA:Algebra F K),letI _hAlgebra:Algebra F K:=hA
  ∃ (hD:FiniteDimensional F K),letI _hDim:FiniteDimensional F K:=hD
  finrank F K=m ∧ ∃ C:Submodule K (Fin n→K),∀U,auVectorRank (algebraMap F K) C U=auRank X k U

def auPurelyMultilinear (X:Submodule F (Fin n→F))(k m:ℕ):Prop:=
  1<m∧auMatrixRepresentable X k m∧¬auVectorRepresentableAt X k m

theorem au_boundary_scalar_code (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hn:2≤n)(hk:k=1∨k=n-1):auVectorRepresentableAt X k (n-1):=by
  obtain ⟨L,hL,hA,hD,hdeg⟩:=au_exact_extension F (n-1) (by omega)
  let :Field L:=hL
  let :Algebra F L:=hA
  let :FiniteDimensional F L:=hD
  refine ⟨L,hL,hA,hD,hdeg,?_⟩
  rcases hk with hk|hk
  · obtain ⟨C,_,h⟩:=rank_one_vector_code (K:=L) hn hdeg X (hX.trans hk)
    exact ⟨C,fun U=>by rw [hk];exact h U⟩
  · obtain ⟨C,_,h⟩:=rank_corank_one_vector_code (K:=L) hn hdeg X (hX.trans hk)
    exact ⟨C,fun U=>by rw [hk];exact h U⟩

/-- Classification of every positive matrix width below the dimension of the ground space. -/
theorem au_subcritical_classification (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hk:0<k)(hk':k<n)(hm:0<m)(hmn:m<n):
    (auMatrixRepresentable X k m↔m=n-1∧(k=1∨k=n-1)) ∧
      ¬auPurelyMultilinear X k m:=by
  have hn:2≤n:=by omega
  have hiff:auMatrixRepresentable X k m↔m=n-1∧(k=1∨k=n-1):=by
    constructor
    · intro h
      have he:m=n-1:=by
        by_contra hn'
        exact au_no_matrix_code_below_n_sub_one X hX hm (by omega) hk hk' h
      have hb:k=1∨k=n-1:=by
        by_contra! hn'
        exact au_no_matrix_code_subcritical X hX hm hmn (by omega) (by omega) h
      exact ⟨he,hb⟩
    · rintro ⟨rfl,hk⟩
      exact au_boundary_matrix_code hn X hX hk
  refine ⟨hiff,?_⟩
  rintro ⟨_,hRep,hPure⟩
  obtain ⟨he,hb⟩:=hiff.mp hRep
  rw [he] at hPure
  exact hPure (au_boundary_scalar_code X hX hn hb)

/-- Section 7(c), exact specified width n−1 parameter classification. -/
theorem alfarano_degen_open_question_c (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hk:0<k)(hk':k<n):
    QMatroidConnectivity.QRank (auRank X k) ∧
      (auMatrixRepresentable X k (n-1) ↔ k=1∨k=n-1) ∧
      ¬auPurelyMultilinear X k (n-1):=by
  obtain ⟨hiff,hno⟩:=au_subcritical_classification (m:=n-1) X hX hk hk' (by omega) (by omega)
  exact ⟨auRank_valid X hX,by simpa using hiff,hno⟩

#print axioms au_subcritical_classification
#print axioms alfarano_degen_open_question_c
end
end PureMulti
