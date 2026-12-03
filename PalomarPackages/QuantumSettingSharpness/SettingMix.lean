module
public import SettingLocalSpan
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {I J A : Type}[Fintype I][Fintype J][Fintype A]

/-- A single sufficiently small strictly positive mixture coefficient works
simultaneously for every deleted setting and every tight word. -/
theorem finite_mix_weights {T : Type}[Fintype T] (hn:0<Fintype.card T)
    (γ : J→T→ℝ) (hs:∀y,(∑ s,γ y s)=1) :
    ∃ e:ℝ,0<e ∧ e<1 ∧
      ∀ y:J, (∀ s:T,0≤(1-e)*(1/(Fintype.card T:ℝ))+e*γ y s) ∧
      (∑ s:T,((1-e)*(1/(Fintype.card T:ℝ))+e*γ y s))=1 := by
  classical
  let n:ℝ:=Fintype.card T
  let M:ℝ:=∑ y:J,∑s:T,|γ y s|
  have np:0<n:=by dsimp[n];exact_mod_cast hn
  have mp:0≤M:=Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _)
  have bound(y:J)(s:T):|γ y s|≤M:=by
    exact (Finset.single_le_sum (fun s _=>abs_nonneg (γ y s)) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (fun z _=>Finset.sum_nonneg fun s _=>abs_nonneg (γ z s)) (Finset.mem_univ y))
  let e:ℝ:=1/(1+n*(M+1))
  have den:0<1+n*(M+1):=by positivity
  have large:1<1+n*(M+1):=by nlinarith [mul_pos np (show 0<M+1 by linarith)]
  have ep:0<e:=one_div_pos.mpr den
  have eu:e<1:=by
    dsimp[e]
    exact (div_lt_iff₀ den).mpr (by simpa using large)
  have balance:(1-e)*(1/n)=e*(M+1):=by
    dsimp[e]
    field_simp
    ring
  have W:(∑ _:T,1/n)=1:=by
    simp[Finset.sum_const,nsmul_eq_mul,←show n=(Fintype.card T:ℝ) from rfl]
    field_simp
  refine ⟨e,ep,eu,?_⟩
  intro y
  constructor
  · intro s
    change 0≤(1-e)*(1/n)+e*γ y s
    rw[balance,←mul_add]
    apply mul_nonneg ep.le
    linarith[neg_abs_le (γ y s),bound y s]
  · change (∑s:T,((1-e)*(1/n)+e*γ y s))=1
    rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,W,hs]
    ring

/-- Valid indispensable binary-Bob normal laws plus a physical double tie
give a genuine quantum behavior requiring every Bob setting jointly. -/
theorem sharp_of_double (F : BellForm I J A) (N : NormalLaws F) (D : DoubleTie F)
    (other : ∀y:J,Nonempty (Delete y)) :
    ∃ p:Beh I J A Bool,RealQuantum p ∧ ¬Local p ∧ ∀y:J,Local (restrict y p) := by
  classical
  let T:=Tight F
  letI : Nonempty T:=⟨⟨D.s,D.sTight⟩⟩
  have hn:0<Fintype.card T:=Fintype.card_pos
  let a:T→I→A:=fun s=>s.val.1
  let b:T→J→Bool:=fun s=>s.val.2
  let c:ℝ:=1/(Fintype.card T:ℝ)
  let p0:Beh I J A Bool:=∑s:T,c•tightDet F s
  have p0q:RealQuantum p0:=by
    refine ⟨T,inferInstance,uniformModel a b hn,?_⟩
    exact uniform_born a b hn
  have p0zero:rawScore F D.x D.y p0=0:=by
    unfold p0
    simp only[map_sum,map_smul,smul_eq_mul,tightDet,rawScore_det]
    have hz (s:T):F.detScore (s.val.1,s.val.2)=0:=s.property
    simp[hz]
  obtain ⟨r,q,hq⟩:=doubleTie_violation F D D.x D.y
  let v:=qubitBeh D.s D.t r q
  have vq:RealQuantum v:=qubit_quantum _ _ _ _
  have hg(y:J):∃ γ:T→ℝ,(∑s,γ s)=1 ∧
      ∑s,γ s•restrict y (tightDet F s)=restrict y v :=
    deletion_expansion F N y (Classical.choice (other y)) D.x D.s D.t r q
  choose γ hγ using hg
  obtain ⟨e,ep,eu,we⟩:=finite_mix_weights hn γ (fun y=>(hγ y).1)
  let p:Beh I J A Bool:=(1-e)•p0+e•v
  have pq:RealQuantum p:=quantum_mix p0 v p0q vq e ep.le eu.le
  have bad:rawScore F D.x D.y p<0:=by
    unfold p
    simp only[map_add,map_smul,smul_eq_mul,p0zero,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg ep hq
  refine ⟨p,pq,(fun h=>not_lt_of_ge (rawScore_local F N D.x D.y p h) bad),?_⟩
  intro y
  let w:T→ℝ:=fun s=>(1-e)*c+e*γ y s
  have hw:∀s,0≤w s:=(we y).1
  have wt:(∑s,w s)=1:=(we y).2
  refine ⟨T,inferInstance,w,a,fun d (z:Delete y)=>b d z.val,hw,wt,?_⟩
  unfold p
  simp only [map_add,map_smul,p0,map_sum]
  rw [←(hγ y).2]
  simp only [Finset.smul_sum,←mul_smul,←Finset.sum_add_distrib,←add_smul]
  apply Finset.sum_congr rfl
  intro s _
  change w s•restrict y (tightDet F s)=w s•det (a s) (fun z:Delete y=>b s z.val)
  rw[tightDet,restrict_det]
#print axioms sharp_of_double
end
end SettingSharp
