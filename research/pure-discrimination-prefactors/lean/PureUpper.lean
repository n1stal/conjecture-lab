module
public import PureBinary

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators
open Finset
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {m:ℕ}[NeZero m]

lemma uniform_C (m:ℕ)[NeZero m]:C (uniformPrior m)=((m-1:ℕ):ℝ)/4 := by
  let c:ℝ:=1/(m:ℝ)
  have hm:0<(m:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hc:0<c:=by positivity
  have h:harm c c=c/2:=by
    unfold harm
    field_simp [hc.ne'] <;> ring
  change pairTotal (m:=m) (fun _ _=>harm c c)=_
  rw [h,pairTotal_const]
  dsimp [c]
  field_simp <;> ring

/-- The first measurement has one oriented row for every pair of
different labels, so each nonzero posterior has at most two labels.
This is a real Gram factorization of the actual complex states. -/
theorem uniform_pair_first {r:ℝ}(hm:2≤m)(hr:0<r)(hre:r≤1/((m-1:ℕ):ℝ)):
    ∃ M:WeightedStep (negativeGram m r) (uniformPrior m),
      (∀y:Fin M.outcomes,∃ i j:Fin m,i≠j ∧ TwoSupported (posterior M y) i j) ∧
      (∑y:Fin M.outcomes,C (posterior M y))=r^2*target m := by
  let k:ℝ:=1/((m-1:ℕ):ℝ)
  have hm0:0<((m-1:ℕ):ℝ):=by exact_mod_cast (show 0<m-1 by omega)
  have hk:0<k:=by positivity
  obtain ⟨x,y,hx,hy,hxy,hprod⟩:=exists_pair_xy hr hk hre
  let c:ℝ:=1/(m:ℝ)
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hc:0<c:=by positivity
  let z(q:Fin m×Fin m)(i:Fin m):ℝ:=Real.sqrt c*pairAmp x y q.1 q.2 i
  have hsum(i j:Fin m):
      (∑q:Fin m×Fin m,z q i*z q j)=
      c*(∑a:Fin m,∑b:Fin m,pairAmp x y a b i*pairAmp x y a b j) := by
    rw [Fintype.sum_prod_type]
    have h(a b:Fin m):z (a,b) i*z (a,b) j=c*(pairAmp x y a b i*pairAmp x y a b j) := by
      unfold z
      have hsq:Real.sqrt c*Real.sqrt c=c:=Real.mul_self_sqrt hc.le
      calc
        _=(Real.sqrt c*Real.sqrt c)*(pairAmp x y a b i*pairAmp x y a b j):=by ring
        _=_:=by rw [hsq]
    simp_rw [h,←mul_sum]
  have hGram(i j:Fin m):((∑q:Fin m×Fin m,z q i*z q j:ℝ):ℂ)=
      weightedGram (negativeGram m r) (uniformPrior m) i j := by
    rw [hsum]
    by_cases he:i=j
    · subst j
      rw [sum_pairAmp_diag,hxy]
      have hk2:((m-1:ℕ):ℝ)*k=1:=by dsimp [k];field_simp
      rw [hk2,mul_one]
      unfold weightedGram
      rw [negativeGram_unit m r i,mul_one]
      change (c:ℂ)=((Real.sqrt c*Real.sqrt c:ℝ):ℂ)
      rw [Real.mul_self_sqrt hc.le]
    · rw [sum_pairAmp_offdiag x y i j he]
      have hp':-2*x*y= -r:=by nlinarith only [hprod]
      rw [hp']
      unfold weightedGram negativeGram
      change ((c*(-r):ℝ):ℂ)=((Real.sqrt c*Real.sqrt c:ℝ):ℂ)*(if i=j then 1 else -(r:ℂ))
      rw [ite_eq_right he,Real.mul_self_sqrt hc.le,Complex.ofReal_mul,Complex.ofReal_neg]
  let M:=realRows (Γ:=negativeGram m r) (p:=uniformPrior m) z hGram
  have hsupport(q:Fin m×Fin m):TwoSupported (fun i=>(z q i)^2) q.1 q.2:=by
    intro i hi hj
    simp [z,pairAmp,hi,hj]
  refine ⟨M,?_,?_⟩
  · intro s
    let e:=Fintype.equivFin (Fin m×Fin m)
    let q:=e.symm s
    have hp(k':Fin m):posterior M s k'=(z q k')^2:=by
      have hh:=realRows_posterior z hGram q k'
      change posterior M (e q) k'=(z q k')^2 at hh
      have he:e q=s:=e.apply_symm_apply s
      rw [he] at hh
      exact hh
    by_cases h:q.1=q.2
    · let i:Fin m:=⟨0,by omega⟩
      let j:Fin m:=⟨1,by omega⟩
      have hij:i≠j:=by intro h';have e':i.val=j.val:=congrArg Fin.val h';simp [i,j] at e'
      refine ⟨i,j,hij,?_⟩
      intro l _ _
      rw [hp]
      simp [z,pairAmp,h]
    · exact ⟨q.1,q.2,h,fun l hl hr=>by rw [hp];exact hsupport q l hl hr⟩
  · have hcval:harm (c*x^2) (c*y^2)=c*r^2*((m-1:ℕ):ℝ)/4 := by
      have hxy2:x^2*y^2=r^2/4:=by
        have h:=congrArg (fun a:ℝ=>a^2) hprod
        nlinarith only [h]
      have hden:c*x^2+c*y^2=c*k:=by rw [←mul_add,hxy]
      unfold harm
      rw [hden]
      apply (div_eq_iff (mul_ne_zero hc.ne' hk.ne')).mpr
      calc
        c*x^2*(c*y^2)=c^2*(x^2*y^2):=by ring
        _=c^2*(r^2/4):=by rw [hxy2]
        _=(c*r^2*((m-1:ℕ):ℝ)/4)*(c*k):=by
          dsimp [k]
          field_simp <;> ring
    have hcost(q:Fin m×Fin m):
        C (fun i=>(z q i)^2)=if q.1=q.2 then 0 else c*r^2*((m-1:ℕ):ℝ)/4 := by
      by_cases h:q.1=q.2
      · simp [z,pairAmp,h,C,pairTotal,harm]
      · rw [ite_eq_right h,C_two h (hsupport q)]
        have h1:(z q q.1)^2=c*x^2:=by
          simp [z,pairAmp,h,mul_pow,Real.sq_sqrt hc.le]
        have h2:(z q q.2)^2=c*y^2:=by
          simp [z,pairAmp,h,Ne.symm h,mul_pow,Real.sq_sqrt hc.le]
        rw [h1,h2,hcval]
    unfold M
    rw [realRows_sum,Fintype.sum_prod_type]
    simp_rw [hcost]
    have hinner(a:Fin m):
        (∑b:Fin m,if a=b then 0 else c*r^2*((m-1:ℕ):ℝ)/4)=
          ((m-1:ℕ):ℝ)*(c*r^2*((m-1:ℕ):ℝ)/4) := by
      have he(b:Fin m):(if a=b then (0:ℝ) else c*r^2*((m-1:ℕ):ℝ)/4)=
          if b≠a then c*r^2*((m-1:ℕ):ℝ)/4 else 0 := by
        by_cases h:a=b
        · subst b;simp
        · simp [h,Ne.symm h]
      simp_rw [he]
      exact sum_ne_const a _
    simp_rw [hinner]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold target c
    field_simp <;> ring

/-- A uniform all-cardinality actual strategy with the matching
second-moment prefactor. Its fourth-moment remainder decays at rate
r^4 after the first two-label measurement. -/
theorem uniform_plan_upper {r:ℝ}(hm:2≤m)(hr:0<r)(hr1:r<1)(hre:r≤1/((m-1:ℕ):ℝ)):
    ∃ K:ℝ,0≤K ∧ ∀ N:ℕ,∃ P:Plan (negativeGram m r) (N+1) (uniformPrior m),
      total C P=r^(2*(N+1))*target m ∧ total G P=r^(4*N)*K := by
  obtain ⟨M,hM,hMC⟩:=uniform_pair_first hm hr hre
  let K:ℝ:=∑y:Fin M.outcomes,G (posterior M y)
  have hK:0≤K:=sum_nonneg fun y _=>G_nonneg (posterior_nonneg M y)
  refine ⟨K,hK,?_⟩
  intro N
  have h(y:Fin M.outcomes):∃ P:Plan (negativeGram m r) N (posterior M y),
      total C P=r^(2*N)*C (posterior M y) ∧
      total G P=r^(4*N)*G (posterior M y) := by
    obtain ⟨i,j,hij,hs⟩:=hM y
    exact binary_plan N hr hr1 (posterior_nonneg M y) hij hs
  choose Q hQ using h
  refine ⟨.branch M Q,?_,?_⟩
  · simp only [total]
    simp_rw [(hQ _).1]
    rw [←mul_sum,hMC,show 2*(N+1)=2*N+2 by omega,pow_add]
    ring
  · simp only [total]
    simp_rw [(hQ _).2]
    rw [←mul_sum]

#print axioms uniform_pair_first
#print axioms uniform_plan_upper
end PurePrefactor
end

