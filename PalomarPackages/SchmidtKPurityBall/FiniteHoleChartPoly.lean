module
public import FiniteHoleChartCovariance

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1000000
variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
abbrev ChartVar (A B:Type*):=A⊕(B⊕B)
abbrev ChartTerm (A B:Type*):=(A×B)×(A×B)×Fin 2

def xKey (a:A):ChartVar A B:=Sum.inl a
def yKey (b:B):ChartVar A B:=Sum.inr (Sum.inl b)
def zKey (b:B):ChartVar A B:=Sum.inr (Sum.inr b)

def chartSampleEquiv(A B:Type*):(ChartVar A B→NoiseΩ)≃ChartSample A B where
  toFun x:=(fun a=>x (Sum.inl a),(fun b=>x (Sum.inr (Sum.inl b)),fun b=>x (Sum.inr (Sum.inr b))))
  invFun p:=Sum.elim p.1 (Sum.elim p.2.1 p.2.2)
  left_inv x:=by funext i;rcases i with a|(b|b) <;> rfl
  right_inv p:=by rcases p with ⟨x,y,z⟩;rfl

def finiteChartAOn(q:A×B→ℂ)(x:ChartVar A B→NoiseΩ):A×B→ℂ:=
  finiteChartA q (chartSampleEquiv A B x)

theorem chartAOn_covariance (q:A×B→ℂ):
    covariance (finiteChartAOn q)=covariance (finiteChartA q):=by
  ext i j
  unfold covariance finiteChartAOn
  exact Fintype.expect_equiv (chartSampleEquiv A B) _ _ (fun x=>rfl)

def chartSlots (u v:A×B)(s:Fin 2):Fin 4→ChartVar A B:=
  if s=0 then ![xKey u.1,xKey v.1,yKey v.2,zKey u.2]
  else ![xKey u.1,xKey v.1,zKey v.2,yKey u.2]

theorem chartSlots_bound (u v:A×B)(s:Fin 2)(r:ChartVar A B):
    slotCount (chartSlots u v s) r≤2:=by
  unfold slotCount
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rcases r with a|(b|b) <;> fin_cases s
  all_goals
    simp [chartSlots,xKey,yKey,zKey]
    try split_ifs <;> omega

def chartExp (t:ChartTerm A B):ChartVar A B→Fin 3:=
  slotExponent (chartSlots t.1 t.2.1 t.2.2) (chartSlots_bound _ _ _)

theorem chartExp_mono (t:ChartTerm A B)(x:ChartVar A B→NoiseΩ):
    varMono (chartExp t) x=∏j,noise (x (chartSlots t.1 t.2.1 t.2.2 j)):=
  slotExponent_mono _ _ _

def chartTermVec (q:A×B→ℂ)(t:ChartTerm A B):A×B→ℂ:=
  Pi.single t.1 (if t.2.2=0 then conj (q t.2.1) else -conj (q t.2.1))

theorem chartTerm_evaluate (q:A×B→ℂ)(x:ChartVar A B→NoiseΩ)(u v:A×B):
    (∑s:Fin 2,(varMono (chartExp (u,v,s)) x •chartTermVec q (u,v,s)) u)=
     conj (q v)*noise (x (xKey u.1))*noise (x (xKey v.1))*
        (noise (x (yKey v.2))*noise (x (zKey u.2))-
         noise (x (zKey v.2))*noise (x (yKey u.2))):=by
  simp only [Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,chartTermVec,Pi.single_eq_same,
    chartExp_mono,chartSlots]
  norm_num [Fin.prod_univ_succ]
  ring

theorem chart_eval_coordinate (q:A×B→ℂ)(x:ChartVar A B→NoiseΩ)(u:A×B):
    finiteChartAOn q x u=
      ∑v:A×B,conj (q v)*noise (x (xKey u.1))*noise (x (xKey v.1))*
        (noise (x (yKey v.2))*noise (x (zKey u.2))-
         noise (x (zKey v.2))*noise (x (yKey u.2))):=by
  unfold finiteChartAOn finiteChartA alternatingTail
  simp only [prodVec,chartSampleEquiv,Equiv.coe_fn_mk,noiseVec]
  unfold chartAlpha chartColumn noiseLinear
  simp only [xKey,yKey,zKey,Fintype.sum_prod_type]
  -- Both independent column sums expand to the identical ordered
  -- Alice/Bob double sum.
  simp only [Finset.sum_mul,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  congr 1
  all_goals
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [noiseVec]
    ring

theorem chart_poly_expansion (q:A×B→ℂ)(x:ChartVar A B→NoiseΩ):
    finiteChartAOn q x=∑t:ChartTerm A B,varMono (chartExp t) x •chartTermVec q t:=by
  funext u
  rw [Finset.sum_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type]
    simp only [chartTerm_evaluate]
    exact chart_eval_coordinate q x u
  · intro w _ hw
    apply sum_eq_zero
    intro v _
    simp [chartTermVec,Pi.single_apply,Ne.symm hw]
  · simp

theorem finiteChartA_holomorphic (q:A×B→ℂ):HoloPoly 4 (finiteChartAOn q):=by
  have t:=holo_of_terms 4 chartExp (chartTermVec q)
    (fun v _=>slotExponent_degree _ _)
  obtain ⟨c,hc,he⟩:=t
  exact ⟨c,hc,fun x=>(chart_poly_expansion q x).trans (he x)⟩

/-- The first physical product chart obeys the genuine dimension-free
positive moment inequality, with its original exact sample covariance. -/
theorem finiteChartA_moment_bound (q:A×B→ℂ)(H:Matrix (A×B) (A×B) ℂ)
    (hh:H.IsHermitian)(hp:∀x:ChartSample A B,0≤(ses H (finiteChartA q x) (finiteChartA q x)).re):
    (1/4:ℝ)^8*(H*covariance (finiteChartA q)*H*covariance (finiteChartA q)).trace.re≤
      (52:ℝ)^16*((H*covariance (finiteChartA q)).trace.re)^2:=by
  have t:=covariance_full_moment (finiteChartA_holomorphic q) H hh
    (fun x=>hp (chartSampleEquiv A B x))
  rw [chartAOn_covariance] at t
  norm_num at t ⊢
  exact t

#print axioms finiteChartA_holomorphic
#print axioms finiteChartA_moment_bound
end
end SchmidtCollar
