module
public import NegReduction

@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate
namespace AbsoluteNegativity
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000

/-- The actual Hermitian square-root version of the trace norm. -/
theorem traceNorm_positive_root {J:Type*}[Fintype J][DecidableEq J]
    (X:Matrix J J ℂ)(h:X.IsHermitian):
    ∃S:Matrix J J ℂ,S.PosSemidef∧S*S=Xᴴ*X∧S.trace.re=hermitianTraceNorm X h:=by
  let U:Matrix J J ℂ:=h.eigenvectorUnitary
  let d:Matrix J J ℂ:=diagonal (fun i=>(h.eigenvalues i:ℂ))
  let e:Matrix J J ℂ:=diagonal (fun i=>((|h.eigenvalues i|:ℝ):ℂ))
  have spec:X=U*d*Uᴴ:=by
    simpa [U,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using h.spectral_theorem
  have uu:Uᴴ*U=1:=h.eigenvectorUnitary.property.1
  have ep:e.PosSemidef:=by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact Complex.nonneg_iff.mpr ⟨by simp,by simp⟩
  refine ⟨U*e*Uᴴ,?_,?_,?_⟩
  · have z:=ep.conjTranspose_mul_mul_same Uᴴ
    rwa [conjTranspose_conjTranspose] at z
  · rw [h.eq,spec]
    have mulself(M:Matrix J J ℂ):(U*M*Uᴴ)*(U*M*Uᴴ)=U*(M*M)*Uᴴ:=by
      simp only [Matrix.mul_assoc]
      rw [←Matrix.mul_assoc Uᴴ U (M*Uᴴ),uu,Matrix.one_mul]
    rw [mulself e,mulself d]
    have sq:e*e=d*d:=by
      unfold e d
      rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
      congr
      funext i
      rw [←Complex.ofReal_mul,←Complex.ofReal_mul]
      congr 1
      rw [←pow_two,sq_abs,pow_two]
    rw [sq]
  · rw [trace_mul_cycle,uu,Matrix.one_mul]
    unfold e hermitianTraceNorm
    rw [trace_diagonal,Complex.re_sum]
    simp

/-- Purity controls the actual trace norm after every global unitary. -/
theorem orbit_traceNorm_bound {A B:Type*}[Fintype A][Fintype B]
    [DecidableEq A][DecidableEq B] (X:Bipartite A B)(hx:X.PosSemidef)
    (U:unitary (Bipartite A B)):
    ∃h:(partialTranspose ((U:Bipartite A B)*X*(U:Bipartite A B)ᴴ)).IsHermitian,
      (hermitianTraceNorm _ h)^2≤(Fintype.card (A×B):ℝ)*frobSq X:=by
  let Y:=(U:Bipartite A B)*X*(U:Bipartite A B)ᴴ
  have hy:Y.IsHermitian:=Matrix.isHermitian_mul_mul_conjTranspose _ hx.isHermitian
  refine ⟨pt_herm hy,?_⟩
  have h:=traceNorm_sq_le (partialTranspose Y) (pt_herm hy)
  rw [pt_frob,show frobSq Y=frobSq X from unitary_frob U X] at h
  exact h

theorem NEGFS_of_frob_real {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
    (X:Bipartite A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (r:ℝ)(hr:0≤r)(hf:(Fintype.card (A×B):ℝ)*frobSq X≤r^2):
    NEGFS X ((r-1)/2):=by
  refine ⟨hx,ht,?_⟩
  intro U
  obtain ⟨h,b⟩:=orbit_traceNorm_bound X hx U
  refine ⟨h,?_⟩
  have n:0≤hermitianTraceNorm _ h:=sum_nonneg fun i _=>abs_nonneg _
  nlinarith only [b.trans hf,n,hr]

theorem state_frob_ratio {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    (Fintype.card (Fin m×Fin n):ℝ)*frobSq (state k m n)=
      (m:ℝ)/((m-k:ℕ):ℝ):=by
  rw [state_frob hk hmn,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have mp:0<((m-k:ℕ):ℝ):=by exact_mod_cast (Nat.sub_pos_of_lt hk)
  field_simp

theorem ratio_le_k_plus_one {k m:ℕ}(hk:k<m):
    (m:ℝ)/((m-k:ℕ):ℝ)≤(k:ℝ)+1:=by
  have hp:0<((m-k:ℕ):ℝ):=by exact_mod_cast (Nat.sub_pos_of_lt hk)
  have h1:1≤((m-k:ℕ):ℝ):=by exact_mod_cast (by omega:1≤m-k)
  rw [div_le_iff₀ hp]
  have hm:(m:ℝ)=(k:ℝ)+((m-k:ℕ):ℝ):=by rw [Nat.cast_sub hk.le];ring
  nlinarith only [hm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr h1)]

theorem state_frob_lt_rank_sq {k m n:ℕ}(hk:2≤k)(hm:k<m)(hn:m≤n):
    (Fintype.card (Fin m×Fin n):ℝ)*frobSq (state k m n)<(k:ℝ)^2:=by
  rw [state_frob_ratio hm hn]
  have h:=ratio_le_k_plus_one hm
  have kr:2≤(k:ℝ):=by exact_mod_cast hk
  exact h.trans_lt (by nlinarith [sq_nonneg ((k:ℝ)-2)])

theorem state_absolute_negativity_strict (k m n:ℕ)(hk:2≤k)(hm:k<m)(hn:m≤n):
    ∀U:unitary (Bipartite (Fin m) (Fin n)),
      ∃h:(partialTranspose ((U:Bipartite (Fin m) (Fin n))*state k m n*
          (U:Bipartite (Fin m) (Fin n))ᴴ)).IsHermitian,
        (hermitianTraceNorm _ h-1)/2<((k:ℝ)-1)/2:=by
  intro U
  obtain ⟨h,b⟩:=orbit_traceNorm_bound (state k m n) (state_psd k m n) U
  refine ⟨h,?_⟩
  have bf:=b.trans_lt (state_frob_lt_rank_sq hk hm hn)
  have n:0≤hermitianTraceNorm _ h:=sum_nonneg fun i _=>abs_nonneg _
  have kr:0≤(k:ℝ):=Nat.cast_nonneg _
  nlinarith only [bf,n,kr]

theorem state_not_PREDFS {k m n:ℕ}(hk:k<m)(hmn:m≤n)(kp:0<k):
    ¬PREDFS k (state k m n):=by
  intro h
  have e:=h.2.2 (1:unitary (Bipartite (Fin m) (Fin n)))
  have e':(reduction k (state k m n)).PosSemidef:=by simpa using e
  exact state_reduction_negative hk hmn kp e'

/-- Full negative answer to the ABMS Section 5.4 spectral containment,
in every nontrivial dimension. The identity already exhibits reduction
failure, although every global unitary satisfies the negativity threshold. -/
theorem spectral_inclusion_false_every_dim (k m n:ℕ)(hk:2≤k)(hm:k<m)(hn:m≤n):
    NEGFS (state k m n) (((k:ℝ)-1)/2) ∧
    ¬PREDFS k (state k m n):=by
  refine ⟨?_,state_not_PREDFS hm hn (by omega)⟩
  refine ⟨state_psd k m n,state_trace hm hn,?_⟩
  intro U
  obtain ⟨h,hlt⟩:=state_absolute_negativity_strict k m n hk hm hn U
  exact ⟨h,hlt.le⟩

/-- Stronger dimension-free obstruction: arbitrarily small positive
absolute-negativity caps cannot certify positive k-reduction. -/
theorem no_positive_dimension_free_cap (k:ℕ)(kp:0<k)(gamma:ℝ)(hg:0<gamma):
    ∃m:ℕ,k<m ∧ ∃X:Bipartite (Fin m) (Fin m),NEGFS X gamma ∧ ¬PREDFS k X:=by
  obtain ⟨N,hN⟩:=exists_nat_gt ((k:ℝ)/(2*gamma))
  have Np:0<(N:ℝ):=lt_of_le_of_lt (by positivity) hN
  have Nnat:0<N:=by exact_mod_cast Np
  let m:=k+N
  have km:k<m:=by unfold m;omega
  have hkN:(k:ℝ)<(N:ℝ)*(2*gamma):=
    (div_lt_iff₀ (by positivity:0<2*gamma)).mp hN
  refine ⟨m,km,state k m m,?_,state_not_PREDFS km le_rfl kp⟩
  have hf:(Fintype.card (Fin m×Fin m):ℝ)*frobSq (state k m m)≤(1+2*gamma)^2:=by
    rw [state_frob_ratio km le_rfl]
    have sub:m-k=N:=by unfold m;omega
    rw [sub,div_le_iff₀ Np]
    have mm:(m:ℝ)=(k:ℝ)+(N:ℝ):=by simp [m]
    rw [mm]
    have q:0≤4*gamma^2*(N:ℝ):=by positivity
    nlinarith only [hkN,q,hg,Np]
  have h:=NEGFS_of_frob_real (state k m m) (state_psd k m m)
    (state_trace km le_rfl) (1+2*gamma) (by linarith) hf
  convert h using 1 <;> ring

#print axioms traceNorm_positive_root
#print axioms state_absolute_negativity_strict
#print axioms spectral_inclusion_false_every_dim
#print axioms no_positive_dimension_free_cap
end
end AbsoluteNegativity
