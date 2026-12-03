module
public import ClarisseWernerEquality
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Fin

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
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

theorem unitary_column_mass (V:unitary (Mat A B))(i:A×B):
    mass (fun p=>(V:Mat A B) p i)=1:=by
  have e:=congrArg (fun T:Mat A B=>T i i) V.property.1
  change ((V:Mat A B)ᴴ*(V:Mat A B)) i i=(1:Mat A B) i i at e
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at e
  have h:linf (fun p=>(V:Mat A B) p i) (fun p=>(V:Mat A B) p i)=1:=by
    simpa [linf,dotProduct,Matrix.conjTranspose_apply,Complex.star_def] using e
  rw [linf_mass] at h
  exact_mod_cast h

theorem unitary_column_dyads (V:unitary (Mat A B))(l:A×B→ℝ):
    (V:Mat A B)*diagonal (fun i=>(l i:ℂ))*(V:Mat A B)ᴴ=
      ∑i,l i •dyad (fun p=>(V:Mat A B) p i) (fun p=>(V:Mat A B) p i):=by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Matrix.smul_apply,dyad_apply,Complex.real_smul]
  apply sum_congr rfl
  intro i _
  rw [Complex.star_def]
  ring

/-- A direct convex decomposition for any spectral threshold t. The
positive and negative spectral deviations consume respectively 1/14
and 1 unit of identity per unit trace deviation. -/
theorem threshold_spectrum_SN2 [Nonempty A][Nonempty B]
    (V:unitary (Mat A B))(l:A×B→ℝ)(hs:∑i,l i=1)(t:ℝ)
    (hcond:1≤((Fintype.card (A×B):ℝ)+14)*t-
      15*∑i,max (t-l i) 0):
    schmidtK 2 ((V:Mat A B)*diagonal (fun i=>(l i:ℂ))*(V:Mat A B)ᴴ):=by
  let p(i:A×B):ℝ:=max (l i-t) 0
  let n(i:A×B):ℝ:=max (t-l i) 0
  let z(i:A×B):A×B→ℂ:=fun j=>(V:Mat A B) j i
  let P(i:A×B):Mat A B:=dyad (z i) (z i)
  have p0(i:A×B):0≤p i:=le_max_right _ _
  have n0(i:A×B):0≤n i:=le_max_right _ _
  have hm(i:A×B):mass (z i)=1:=unitary_column_mass V i
  have hP(i:A×B):(P i).PosSemidef:=Matrix.posSemidef_vecMulVec_self_star _
  have trP(i:A×B):(P i).trace=1:=by
    dsimp [P]
    rw [trace_dyad,linf_mass,hm,Complex.ofReal_one]
  have split(i:A×B):l i=t+p i-n i:=by
    dsimp [p,n]
    rcases le_total (l i) t with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
  have sumSplit:(1:ℝ)=(Fintype.card (A×B):ℝ)*t+(∑i,p i)-∑i,n i:=by
    rw [←hs]
    calc
      _=∑i,(t+p i-n i):=sum_congr rfl fun i _=>split i
      _=_:=by rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul];simp
  let a:ℝ:=t-(∑i,p i)/14-∑i,n i
  have ha:0≤a:=by
    change 1≤((Fintype.card (A×B):ℝ)+14)*t-15*∑i,n i at hcond
    dsimp [a]
    linarith
  have hpSum:schmidtK 2 (∑i,(p i/14) •((1:Mat A B)+(14:ℝ) •P i)):=by
    apply SN2_sum
    intro i
    exact SNk_smul (clarisse_schmidt_two_white_noise (P i) (hP i) (trP i) 14 (by norm_num) (by norm_num)) _ (by positivity)
  have hnSum:schmidtK 2 (∑i,n i •((1:Mat A B)-P i)):=by
    apply SN2_sum
    intro i
    have h:=clarisse_schmidt_two_white_noise (P i) (hP i) (trP i) (-1) (by norm_num) (by norm_num)
    exact SNk_smul (by simpa [sub_eq_add_neg] using h) _ (n0 i)
  have hzero:schmidtK 2 (a •(1:Mat A B)):=SNk_smul SN2_one a ha
  have hAll:=SN2_add (SN2_add hpSum hnSum) hzero
  have pExpand:(∑i,(p i/14) •((1:Mat A B)+(14:ℝ) •P i))=
      ((∑i,p i)/14) •(1:Mat A B)+∑i,p i •P i:=by
    simp_rw [smul_add,smul_smul,sum_add_distrib,←sum_smul,←Finset.sum_div]
    have e(i:A×B):p i/14*14=p i:=by ring
    simp_rw [e]
  have nExpand:(∑i,n i •((1:Mat A B)-P i))=
      (∑i,n i) •(1:Mat A B)-∑i,n i •P i:=by
    simp_rw [smul_sub,sum_sub_distrib,←sum_smul]
  have identity:∑i,P i=(1:Mat A B):=by
    have e:=unitary_column_dyads V (fun _=>1)
    simp only [Complex.ofReal_one,diagonal_one,Matrix.mul_one,one_smul] at e
    have hu:(V:Mat A B)*(V:Mat A B)ᴴ=1:=V.property.2
    rw [hu] at e
    exact e.symm
  have lExpand:(∑i,l i •P i)=t •(1:Mat A B)+∑i,p i •P i-∑i,n i •P i:=by
    calc
      _=∑i,(t+p i-n i) •P i:=sum_congr rfl fun i _=>by rw [←split i]
      _=_:=by simp_rw [sub_smul,add_smul,sum_sub_distrib,sum_add_distrib,←smul_sum,identity]
  have combined:(∑i,(p i/14) •((1:Mat A B)+(14:ℝ) •P i))+
      (∑i,n i •((1:Mat A B)-P i))+a •(1:Mat A B)=∑i,l i •P i:=by
    rw [pExpand,nExpand,lExpand]
    ext i j
    simp [Complex.real_smul,a]
    push_cast
    ring
  rw [combined] at hAll
  rw [unitary_column_dyads]
  exact hAll

theorem absolute_SN2_of_spectral_threshold (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (t:ℝ)(hcond:1≤((Fintype.card (A×B):ℝ)+14)*t-
      15*∑i,max (t-hr.isHermitian.eigenvalues i) 0):
    ∀U:unitary (Mat A B),schmidtK 2 ((U:Mat A B)*rho*(U:Mat A B)ᴴ):=by
  classical
  have hn:Nonempty (A×B):=by
    by_contra h
    letI:IsEmpty (A×B):=not_nonempty_iff.mp h
    simp [Matrix.trace] at ht
  let p:A×B:=Classical.choice hn
  letI:Nonempty A:=⟨p.1⟩
  letI:Nonempty B:=⟨p.2⟩
  let l:=hr.isHermitian.eigenvalues
  let V:=hr.isHermitian.eigenvectorUnitary
  have hs:(∑i,l i)=1:=by
    have e:=congrArg Complex.re hr.isHermitian.trace_eq_sum_eigenvalues
    simpa [ht,l,Complex.re_sum,Function.comp_def] using e.symm
  have spec:rho=(V:Mat A B)*diagonal (fun i=>(l i:ℂ))*(V:Mat A B)ᴴ:=by
    simpa [V,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hr.isHermitian.spectral_theorem
  intro U
  have h:=threshold_spectrum_SN2 (U*V) l hs t hcond
  rw [spec]
  simpa [Matrix.conjTranspose_mul,Matrix.mul_assoc] using h

/-- Pass from Mathlib's actual Hermitian eigenvalues indexed by physical
coordinates to their canonically nondecreasing ordering indexed by Fin. -/
theorem true_ascending_sum (rho:Mat A B)(hr:rho.PosSemidef)(f:ℝ→ℝ):
    (∑i:A×B,f (hr.isHermitian.eigenvalues i))=
      ∑j:Fin (Fintype.card (A×B)),f (hr.isHermitian.eigenvalues₀ j.rev):=by
  let d:=Fintype.card (A×B)
  let e:Fin d≃A×B:=Fintype.equivOfCardEq (Fintype.card_fin d)
  calc
    _=∑j:Fin d,f (hr.isHermitian.eigenvalues (e j)):=(e.sum_comp _).symm
    _=∑j:Fin d,f (hr.isHermitian.eigenvalues₀ j):=by
      apply sum_congr rfl
      intro j _
      simp [Matrix.IsHermitian.eigenvalues,e]
    _=_:=(Equiv.sum_comp (Fin.revPerm : Fin d ≃ Fin d) (fun j=>f (hr.isHermitian.eigenvalues₀ j))).symm

/-- The prescribed natural cut index always exists for a trace-one
matrix, including the one-dimensional boundary. -/
theorem abms_cut_exists (rho:Mat A B)(ht:rho.trace=1):
    ∃c:Fin (Fintype.card (A×B)),c.val=(Fintype.card (A×B)+13)/15:=by
  have hd:0<Fintype.card (A×B):=by
    by_contra h
    have hc:Fintype.card (A×B)=0:=by omega
    letI:IsEmpty (A×B):=Fintype.card_eq_zero_iff.mp hc
    simp [Matrix.trace] at ht
  have hlt:(Fintype.card (A×B)+13)/15<Fintype.card (A×B):=by
    apply (Nat.div_lt_iff_lt_mul (by decide:0<15)).2
    omega
  exact ⟨⟨_,hlt⟩,rfl⟩

/-- ABMS (2026) Conjecture 1, both exact spectral inequalities,
at Schmidt number two. The ascending lambda is the actual Mathlib
eigenvalue multiset with its canonical reverse order. The natural
(D+13)/15 calculation is ceil((D-1)/15) for D>0. -/
theorem abms_conjecture_one_chi_two (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (h:
      let d:=Fintype.card (A×B)
      let l:=fun i:Fin d=>hr.isHermitian.eigenvalues₀ i.rev
      (∀i:Fin d,((d:ℝ)+14)⁻¹≤l i) ∨
      ∃c:Fin d,c.val=(d+13)/15∧
        1≤15*(∑i∈Iio c,l i)+((d:ℝ)-15*(c.val:ℝ)+14)*l c):
    ∀U:unitary (Mat A B),schmidtK 2 ((U:Mat A B)*rho*(U:Mat A B)ᴴ):=by
  classical
  let d:=Fintype.card (A×B)
  let l:=fun i:Fin d=>hr.isHermitian.eigenvalues₀ i.rev
  have hmono:Monotone l:=fun i j hij=>hr.isHermitian.eigenvalues₀_antitone (Fin.rev_anti hij)
  change (∀i:Fin d,((d:ℝ)+14)⁻¹≤l i)∨
      ∃c:Fin d,c.val=(d+13)/15∧
        1≤15*(∑i∈Iio c,l i)+((d:ℝ)-15*(c.val:ℝ)+14)*l c at h
  rcases h with hmin|⟨c,hc,hcut⟩
  · let t:ℝ:=((d:ℝ)+14)⁻¹
    apply absolute_SN2_of_spectral_threshold rho hr ht t
    rw [true_ascending_sum rho hr (fun x=>max (t-x) 0)]
    change 1≤((d:ℝ)+14)*t-15*∑i:Fin d,max (t-l i) 0
    have zero:(∑i:Fin d,max (t-l i) 0)=0:=sum_eq_zero fun i _=>max_eq_right (sub_nonpos.mpr (hmin i))
    rw [zero,mul_zero,sub_zero]
    dsimp [t]
    rw [mul_inv_cancel₀ (by positivity :((d:ℝ)+14)≠0)]
  let t:=l c
  apply absolute_SN2_of_spectral_threshold rho hr ht t
  rw [true_ascending_sum rho hr (fun x=>max (t-x) 0)]
  change 1≤((d:ℝ)+14)*t-15*∑i:Fin d,max (t-l i) 0
  have sumDef:(∑i:Fin d,max (t-l i) 0)=∑i∈Iio c,(t-l i):=by
    have e:(∑i∈Iio c,max (t-l i) 0)=∑i:Fin d,max (t-l i) 0:=by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hle : c ≤ i :=le_of_not_gt (fun hc=>hi (mem_Iio.mpr hc))
      exact max_eq_right (sub_nonpos.mpr (hmono hle))
    rw [←e]
    apply sum_congr rfl
    intro i hi
    exact max_eq_left (sub_nonneg.mpr (hmono (le_of_lt (mem_Iio.mp hi))))
  rw [sumDef,sum_sub_distrib,sum_const,nsmul_eq_mul,Fin.card_Iio]
  dsimp [t]
  nlinarith only [hcut]

#print axioms threshold_spectrum_SN2
#print axioms absolute_SN2_of_spectral_threshold
#print axioms abms_conjecture_one_chi_two
end
end ClarisseK2

