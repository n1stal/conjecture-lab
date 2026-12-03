module
public import SameFactorPair
public import ObliqueProductCorrection

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 700000
variable {A B I:Type*}[Fintype A][Fintype B][Fintype I]
  [DecidableEq A][DecidableEq B][DecidableEq I]

/-- For an approximate product orthonormal family whose normalized pair
sums are also approximate products, all columns are close to one common
local-factor family. Every constant is dimension independent. -/
theorem common_factor_family [Nonempty I](q:I→A×B→ℂ)(a:I→A→ℂ)(b:I→B→ℂ)
    (hq:∀i,eNorm (q i)=1)(ha:∀i,eNorm (a i)=1)(hb:∀i,eNorm (b i)=1)
    (horth:∀i j,i≠j→linf (q i) (q j)=0)
    {η:ℝ}(he:0≤η)(he':η≤1/1000)
    (hn:∀i,eNorm (prodVec (a i) (b i)-q i)≤η)
    (hs:∀i j,i≠j→∃x:A→ℂ,∃y:B→ℂ,eNorm x=1∧eNorm y=1∧
      eNorm (holeFrameScale •(q i+q j)-prodVec x y)≤η):
    (∃a0:A→ℂ,∃b':I→B→ℂ,eNorm a0=1∧∀i,eNorm (prodVec a0 (b' i)-q i)≤33*η)∨
    (∃a':I→A→ℂ,∃b0:B→ℂ,eNorm b0=1∧∀i,eNorm (prodVec (a' i) b0-q i)≤33*η):=by
  classical
  let i0:I:=Classical.choice inferInstance
  have hpair(i j:I)(hne:i≠j):=
    same_factor_pair (a i) (a j) (b i) (b j) (q i) (q j) (ha i) (ha j) (hb i) (hb j)
      (hq i) (hq j) (horth i j hne) he he' (hn i) (hn j) (hs i j hne)
  have hcl:(∀i,∃z:ℂ,‖z‖=1∧eNorm (a i-z •a i0)≤32*η)∨
      (∀i,∃z:ℂ,‖z‖=1∧eNorm (b i-z •b i0)≤32*η):=by
    by_cases hB:∃j:I,j≠i0∧1/2≤‖linf (b j) (b i0)‖∧‖linf (a j) (a i0)‖≤4*η∧
        ∃z:ℂ,‖z‖=1∧eNorm (b j-z •b i0)≤32*η
    · right
      obtain ⟨j,hj,hB1,hB2,z,hz,hB3⟩:=hB
      intro i
      by_cases hi:i=i0
      · subst i
        exact ⟨1,by simp,by rw [one_smul,sub_self,eNorm_zero];positivity⟩
      · rcases hpair i i0 hi with hA|hB'
        · obtain ⟨hA1,hA2,w,hw,hA3⟩:=hA
          have ea:‖linf (a i0) (a j)‖≤4*η:=by
            rw [norm_linf_symm];exact hB2
          have eb:‖linf (b i0) (b i)‖≤4*η:=by
            rw [norm_linf_symm];exact hA2
          have e1:=phase_near_orth (a i) (a i0) (a j) (ha j) w hw ea hA3
          have e2:=phase_near_orth (b j) (b i0) (b i) (hb i) z hz eb hB3
          rw [norm_linf_symm (b j) (b i)] at e2
          have hne:i≠j:=by
            intro e
            subst i
            rw [SchmidtTwo.linf_mass,←eNorm_sq,ha,one_pow,Complex.ofReal_one,norm_one] at e1
            linarith
          rcases hpair i j hne with hh|hh
          · exfalso;linarith [hh.1]
          · exfalso;linarith [hh.1]
        · exact hB'.2.2
    · left
      intro i
      by_cases hi:i=i0
      · subst i
        exact ⟨1,by simp,by rw [one_smul,sub_self,eNorm_zero];positivity⟩
      · rcases hpair i i0 hi with hA|hh
        · exact hA.2.2
        · exact False.elim (hB ⟨i,hi,hh⟩)
  rcases hcl with hA|hB
  · choose z hz hc using hA
    left
    refine ⟨a i0,fun i=>z i •b i,ha i0,?_⟩
    intro i
    have e:prodVec (a i0) (z i •b i)-prodVec (a i) (b i)=
        prodVec (z i •a i0-a i) (b i):=by
      funext p
      simp [prodVec,Pi.smul_apply]
      ring
    have hn1:eNorm (prodVec (a i0) (z i •b i)-prodVec (a i) (b i))≤32*η:=by
      rw [e,eNorm_product,hb,eNorm_sub_symm (z i •a i0) (a i),mul_one]
      exact hc i
    exact (eNorm_triangle_sub _ (prodVec (a i) (b i)) _).trans (by linarith [hn i])
  · choose z hz hc using hB
    right
    refine ⟨fun i=>z i •a i,b i0,hb i0,?_⟩
    intro i
    have e:prodVec (z i •a i) (b i0)-prodVec (a i) (b i)=
        prodVec (a i) (z i •b i0-b i):=by
      funext p
      simp [prodVec,Pi.smul_apply]
      ring
    have hn1:eNorm (prodVec (z i •a i) (b i0)-prodVec (a i) (b i))≤32*η:=by
      rw [e,eNorm_product,ha,eNorm_sub_symm (z i •b i0) (b i),one_mul]
      exact hc i
    exact (eNorm_triangle_sub _ (prodVec (a i) (b i)) _).trans (by linarith [hn i])

def columnsOf {J:Type*}(q:I→J→ℂ):Matrix J I ℂ:=fun j i=>q i j

theorem columnsOrthonormal {J:Type*}[Fintype J][DecidableEq J]
    (q:I→J→ℂ)(hq:∀i,eNorm (q i)=1)(horth:∀i j,i≠j→linf (q i) (q j)=0):
    (columnsOf q)ᴴ*columnsOf q=1:=by
  ext i j
  change linf (q i) (q j)=_
  by_cases h:i=j
  · subst j
    rw [SchmidtTwo.linf_mass,←eNorm_sq,hq,one_pow,Complex.ofReal_one,Matrix.one_apply_eq]
  · rw [horth i j h,Matrix.one_apply_ne h]

theorem columnsDistance {J:Type*}[Fintype J][DecidableEq J]
    (p q:I→J→ℂ)(d:ℝ)(hd:0≤d)(h:∀i,eNorm (p i-q i)≤d):
    ‖columnsOf p-columnsOf q‖≤Real.sqrt (Fintype.card I)*d:=by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hd)).mp
  rw [frob_sq_sum,mul_pow,Real.sq_sqrt (by positivity:0≤(Fintype.card I:ℝ)),sum_comm]
  have h1(i:I): (∑j:J,‖(columnsOf p-columnsOf q) j i‖^2)≤d^2:=by
    have t:=(sq_le_sq₀ (eNorm_nonneg _) hd).mpr (h i)
    rw [eNorm_sq,SchmidtTwo.mass] at t
    simpa [columnsOf,Complex.normSq_eq_norm_sq] using t
  exact (sum_le_sum (s:=univ) (fun i _=>h1 i)).trans (by simp)

end
end SchmidtCollar
#print axioms SchmidtCollar.common_factor_family
#print axioms SchmidtCollar.columnsDistance
