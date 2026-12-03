module
public import NegStatement

@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate
namespace AbsoluteNegativity
noncomputable section
variable {A B J:Type*} [Fintype A] [Fintype B] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq J]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000

theorem trace_frob (X:Matrix J J ℂ):
    (Xᴴ*X).trace.re=frobSq X:=by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,frobSq]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  change (conj (X i j)*X i j).re=_
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem unitary_frob (U:unitary (Matrix J J ℂ))(X:Matrix J J ℂ):
    frobSq ((U:Matrix J J ℂ)*X*(U:Matrix J J ℂ)ᴴ)=frobSq X:=by
  let M:Matrix J J ℂ:=U
  have hu:Mᴴ*M=1:=U.property.1
  have hs:(M*X*Mᴴ)ᴴ*(M*X*Mᴴ)=M*(Xᴴ*X)*Mᴴ:=by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Mᴴ M (X*Mᴴ),hu,Matrix.one_mul]
  rw [←trace_frob,←trace_frob]
  change ((M*X*Mᴴ)ᴴ*(M*X*Mᴴ)).trace.re=(Xᴴ*X).trace.re
  rw [hs,Matrix.trace_mul_cycle,hu,Matrix.one_mul]

theorem pt_herm {X:Bipartite A B}(h:X.IsHermitian):
    (partialTranspose X).IsHermitian:=by
  ext p q
  change conj (X (q.1,p.2) (p.1,q.2))=X (p.1,q.2) (q.1,p.2)
  exact congrFun (congrFun h.eq (p.1,q.2)) (q.1,p.2)

theorem pt_frob(X:Bipartite A B):
    frobSq (partialTranspose X)=frobSq X:=by
  unfold frobSq partialTranspose
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl;intro a _
  calc
    (∑ b:B,∑ c:A,∑ d:B,‖X (a,d) (c,b)‖^2)=
        ∑c:A,∑b:B,∑d:B,‖X (a,d) (c,b)‖^2:=sum_comm
    _=∑c:A,∑b:B,∑d:B,‖X (a,b) (c,d)‖^2:=by
      apply sum_congr rfl;intro c _
      exact sum_comm
    _=∑b:B,∑c:A,∑d:B,‖X (a,b) (c,d)‖^2:=sum_comm

theorem eigen_frob (X:Matrix J J ℂ)(h:X.IsHermitian):
    frobSq X=∑i,(h.eigenvalues i)^2:=by
  let U:=h.eigenvectorUnitary
  have spec:X=(U:Matrix J J ℂ)*diagonal (fun i=>(h.eigenvalues i:ℂ))*(U:Matrix J J ℂ)ᴴ:=by
    simpa [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using h.spectral_theorem
  conv_lhs => rw [spec,unitary_frob]
  unfold frobSq
  apply sum_congr rfl;intro i _
  rw [sum_eq_single i]
  · simp
  · intro j hj hji
    simp [diagonal_apply,Ne.symm hji]
  · simp

theorem traceNorm_sq_le (X:Matrix J J ℂ)(h:X.IsHermitian):
    (hermitianTraceNorm X h)^2≤(Fintype.card J:ℝ)*frobSq X:=by
  rw [eigen_frob X h]
  have e:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset J) (fun i=>|h.eigenvalues i|) (fun _=>1)
  simpa [hermitianTraceNorm,sq_abs,mul_comm] using e

/-- The Frobenius-purity bound applies to every global unitary and the
actual physical partial transpose trace norm. -/
theorem NEGFS_of_frob (X:Bipartite A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (k:ℕ)(hk:0≤(k:ℝ))(hf:(Fintype.card (A×B):ℝ)*frobSq X≤(k:ℝ)^2):
    NEGFS X (((k:ℝ)-1)/2):=by
  refine ⟨hx,ht,?_⟩
  intro U
  let Y:=(U:Bipartite A B)*X*(U:Bipartite A B)ᴴ
  have hy:Y.IsHermitian:=Matrix.isHermitian_mul_mul_conjTranspose _ hx.isHermitian
  refine ⟨pt_herm hy,?_⟩
  have b:=traceNorm_sq_le (partialTranspose Y) (pt_herm hy)
  rw [pt_frob,show frobSq Y=frobSq X from unitary_frob U X] at b
  have n:0≤hermitianTraceNorm (partialTranspose Y) (pt_herm hy):=
    sum_nonneg fun i _=>abs_nonneg _
  change (hermitianTraceNorm (partialTranspose Y) (pt_herm hy)-1)/2≤_
  nlinarith only [b.trans hf,n,hk]

#print axioms NEGFS_of_frob

end
end AbsoluteNegativity
