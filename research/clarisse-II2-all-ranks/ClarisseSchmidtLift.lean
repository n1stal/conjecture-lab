module
public import ClarisseResidual
public import ClarisseLocalFrame

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- The arbitrary-dimensional pure-state white-noise endpoint. The proof
constructs the genuine Schmidt isometries from the spectral decomposition
of the rectangular amplitude's Gram matrix, omitting exactly its zero
singular values. No Schmidt decomposition is assumed as a hypothesis. -/
theorem pure_fourteen (z:A×B→ℂ)(hz:mass z=1):
    schmidtK 2 ((1:Mat A B)+(14:ℝ) •dyad z z):=by
  classical
  have hn:Nonempty (A×B):=by
    by_contra h
    letI:IsEmpty (A×B):=not_nonempty_iff.mp h
    simp [mass] at hz
  let p0:A×B:=Classical.choice hn
  letI:Nonempty A:=⟨p0.1⟩
  letI:Nonempty B:=⟨p0.2⟩
  let M:Matrix A B ℂ:=fun i j=>z (i,j)
  let P:=Mᴴ*M
  have hP:P.PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self M
  let U0:=hP.isHermitian.eigenvectorUnitary
  let U:Matrix B B ℂ:=U0
  let l:=hP.isHermitian.eigenvalues
  let W:=M*U
  have u1:Uᴴ*U=1:=U0.property.1
  have u2:U*Uᴴ=1:=U0.property.2
  have spec:P=U*diagonal (fun i=>(l i:ℂ))*Uᴴ:=by
    simpa [U0,U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hP.isHermitian.spectral_theorem
  have l0(i:B):0≤l i:=hP.eigenvalues_nonneg i
  have hW:Wᴴ*W=diagonal (fun i=>(l i:ℂ)):=by
    unfold W
    rw [conjTranspose_mul]
    calc
      _=Uᴴ*P*U:=by simp [P,Matrix.mul_assoc]
      _=(Uᴴ*U)*diagonal (fun i=>(l i:ℂ))*(Uᴴ*U):=by rw [spec];simp [Matrix.mul_assoc]
      _=_:=by rw [u1,Matrix.one_mul,Matrix.mul_one]
  have wMass(i:B):mass (fun j:A=>W j i)=l i:=by
    have e:=congrArg (fun T:Matrix B B ℂ=>T i i) hW
    have h:linf (fun j:A=>W j i) (fun j:A=>W j i)=(l i:ℂ):=by
      simpa [linf,dotProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] using e
    rw [linf_mass] at h
    exact_mod_cast h
  have wzero(i:B)(hi:¬0<l i):∀j:A,W j i=0:=by
    have lz:l i=0:=le_antisymm (le_of_not_gt hi) (l0 i)
    have m:=wMass i
    rw [lz] at m
    have h:(fun j:A=>W j i)=0:=by
      by_contra h
      linarith [mass_pos h]
    intro j
    exact congrFun h j
  let J:Type _:={i:B // 0<l i}
  letI:Fintype J:=Fintype.ofFinite _
  let a:J→ℝ:=fun i=>Real.sqrt (l i.val)
  have ha(i:J):0<a i:=Real.sqrt_pos_of_pos i.property
  have asq(i:J):(a i)^2=l i.val:=Real.sq_sqrt i.property.le
  have trP:P.trace.re=mass z:=by
    change (∑i:B,(Mᴴ*M) i i).re=mass z
    rw [Complex.re_sum]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.re_sum]
    simp only [mass,Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change (conj (z (i,j))*z (i,j)).re=normSq (z (i,j))
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  have lsum:(∑i:B,l i)=1:=by
    have e:=congrArg Complex.re hP.isHermitian.trace_eq_sum_eigenvalues
    have et:P.trace.re=∑i:B,l i:=by simpa [l,Complex.re_sum,Function.comp_def] using e
    rw [←et,trP,hz]
  let S:Finset B:=univ.filter (fun i=>0<l i)
  have sMem(i:B):i∈S↔0<l i:=by simp [S]
  have sl:(∑i∈S,l i)=∑i:B,l i:=by
    apply sum_subset (subset_univ _)
    intro i _ h
    exact le_antisymm (le_of_not_gt (fun h'=>h ((sMem i).2 h'))) (l0 i)
  have jl:(∑i:J,l i.val)=∑i∈S,l i:=(sum_subtype S sMem l).symm
  have amass:∑i:J,(a i)^2=1:=by simp_rw [asq];rw [jl,sl,lsum]
  have jn:Nonempty J:=by
    by_contra h
    letI:IsEmpty J:=not_nonempty_iff.mp h
    simp at amass
  letI:=jn
  let L:Matrix A J ℂ:=fun i j=>W i j.val/(a j:ℂ)
  let R:Matrix B J ℂ:=fun i j=>conj (U i j.val)
  have hL:Lᴴ*L=1:=by
    ext i j
    have e:=congrArg (fun T:Matrix B B ℂ=>T i.val j.val) hW
    have hsum:(∑k:A,conj (W k i.val)*W k j.val)=
        if i.val=j.val then (l i.val:ℂ) else 0:=by
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,Complex.star_def] using e
    change (∑k:A,conj (W k i.val/(a i:ℂ))*(W k j.val/(a j:ℂ)))=(1:Matrix J J ℂ) i j
    calc
      _=(∑k:A,conj (W k i.val)*W k j.val)/((a i:ℂ)*(a j:ℂ)):=by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro k _
        have aux (x y:ℂ)(s t:ℝ):
            conj (x/(s:ℂ))*(y/(t:ℂ))=conj x*y/((s:ℂ)*(t:ℂ)):=by
          rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm]
        exact aux (W k i.val) (W k j.val) (a i) (a j)
      _=(1:Matrix J J ℂ) i j:=by
        rw [hsum]
        by_cases h:i=j
        · subst j
          simp [Matrix.one_apply]
          have an:(a i:ℂ)≠0:=by exact_mod_cast (ha i).ne'
          have hsq:((a i:ℂ))^2=(l i.val:ℂ):=by rw [←Complex.ofReal_pow,asq]
          rw [←pow_two,←hsq]
          exact div_self (pow_ne_zero _ an)
        · have hval:i.val≠j.val:=fun e=>h (Subtype.ext e)
          simp [Matrix.one_apply,h,hval]
  have hR:Rᴴ*R=1:=by
    ext i j
    have e:=congrArg (fun T:Matrix B B ℂ=>T i.val j.val) u1
    have hsum:(∑k:B,conj (U k i.val)*U k j.val)=
        if i.val=j.val then (1:ℂ) else 0:=by
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Complex.star_def] using e
    have ee:=congrArg conj hsum
    change (∑k:B,conj (conj (U k i.val))*conj (U k j.val))=(1:Matrix J J ℂ) i j
    rw [map_sum] at ee
    simp only [map_mul,Complex.conj_conj] at ee
    calc
      _=∑k:B,U k i.val*conj (U k j.val):=by
        apply sum_congr rfl
        intro k _
        rw [Complex.conj_conj]
      _=conj (if i.val=j.val then (1:ℂ) else 0):=ee
      _=_:=by
        by_cases h:i=j
        · subst j;simp [Matrix.one_apply]
        · have hval:i.val≠j.val:=fun e=>h (Subtype.ext e)
          simp [Matrix.one_apply,h,hval]
  have M_eq:M=W*Uᴴ:=by
    unfold W
    rw [Matrix.mul_assoc,u2,Matrix.mul_one]
  have entry_sum(i:A)(j:B): z (i,j)=∑k:J,W i k.val*conj (U j k.val):=by
    have e:=congrArg (fun T:Matrix A B ℂ=>T i j) M_eq
    simp only [M,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] at e
    rw [e]
    have he:(∑k∈S,W i k*conj (U j k))=∑k:B,W i k*conj (U j k):=by
      apply sum_subset (subset_univ _)
      intro k _ hk
      rw [wzero k (fun h=>hk ((sMem k).2 h)) i,zero_mul]
    rw [←he,sum_subtype S sMem]
  have zEq:(L⊗ₖR)*ᵥdiagVec a=z:=by
    ext p
    rcases p with ⟨i,j⟩
    calc
      _=∑k:J,L i k*R j k*(a k:ℂ):=by
        simp only [Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Fintype.sum_prod_type,diagVec]
        apply sum_congr rfl
        intro k _
        rw [sum_eq_single k]
        · simp
        · intro h _ hne;simp [Ne.symm hne]
        · simp
      _=∑k:J,W i k.val*conj (U j k.val):=by
        apply sum_congr rfl;intro k _
        dsimp [L,R]
        have an:(a k:ℂ)≠0:=by exact_mod_cast (ha k).ne'
        field_simp [an]
      _=_:=(entry_sum i j).symm
  exact lift_diagonal_pure L R hL hR z a zEq (diagonal_pure_fourteen a ha amass)

#print axioms pure_fourteen
end
end ClarisseK2

