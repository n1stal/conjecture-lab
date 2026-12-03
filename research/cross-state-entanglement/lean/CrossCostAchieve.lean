module
public import CrossApproxError
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Topology
namespace PlatypusPPT
namespace General
namespace Cross
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
variable {m:ℕ}

/-- Stronger achievability: only explicit one-way LOCC instruments
are used. This supplies the LOCC upper bound while the converse
allows every completely PPT-preserving CPTP map. -/
def OneWayCostAchievable (w:Weights m)(R:ℝ):Prop:=
  ∀ε:ℝ,0<ε→∃N0:ℕ,∀N≥N0,∃K:ℕ,0<K∧
    (K:ℝ)≤Real.exp ((N:ℝ)*(R+ε))∧
    ∃L:DilutionMap m N K,OneWay L∧TestClose ε (L (phi K)) (wordTensor w.state N)

theorem OneWayCostAchievable.ppt {w:Weights m}{R:ℝ}(h:OneWayCostAchievable w R):
    CostAchievable w R:=by
  intro ε hε
  obtain ⟨N0,hN0⟩:=h ε hε
  refine ⟨N0,?_⟩
  intro N hN
  obtain ⟨K,hK,hR,L,hL,hClose⟩:=hN0 N hN
  exact ⟨K,hK,hR,L,hL.PPT,hClose⟩

theorem cross_cost_achieve (w:Weights m){R:ℝ}(hR:w.cost≤R):
    OneWayCostAchievable w R:=by
  intro ε hε
  let η:=ε/2
  let γ:=ε/2
  have hη:0<η:=by unfold η;positivity
  have hγ:0<γ:=by unfold γ;positivity
  obtain ⟨δ,hδ,N1,hN1⟩:=good_cost_rate w hη
  have hdelta:0<ε/(2*(2+1/γ)):=by positivity
  obtain ⟨N2,hN2⟩:=eventually_atTop.mp ((exp_error_limit m hδ).eventually_lt_const hdelta)
  obtain ⟨N3,hN3⟩:=eventually_atTop.mp ((polynomial_exp_limit (2*m) (a:=ε/2) (by positivity)).eventually_lt_const (show (0:ℝ)<1 by norm_num))
  refine ⟨max N1 (max N2 N3),?_⟩
  intro N hN
  have h1:N1≤N:=(le_max_left _ _).trans hN
  have h2:N2≤N:=((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h3:N3≤N:=((le_max_right _ _).trans (le_max_right _ _)).trans hN
  let x:=Real.exp ((N:ℝ)*(R+ε))
  let K:=⌊x⌋₊
  have hx:1≤x:=by
    unfold x
    rw[←Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (Nat.cast_nonneg N) (by linarith[cost_nonneg w]))
  have hK:0<K:=by
    have he:1≤K:=Nat.le_floor (by simpa using hx)
    omega
  have hKx:(K:ℝ)≤x:=Nat.floor_le (zero_le_one.trans hx)
  have hgood (t:CT m N)(ht:iidNear w.q w.a w.beta δ t):
      typeRowValue (ones m) t≤Real.exp ((N:ℝ)*(w.cost+η)):=(hN1 N h1 t ht).2
  have hpoly:(counterDimension m N:ℝ)*Real.exp ((N:ℝ)*(w.cost+η))≤x:=by
    have hp:=hN3 N h3
    have he:(counterDimension m N:ℝ)*Real.exp (-(ε/2)*(N:ℝ))≤1:=by
      unfold counterDimension
      simpa only[Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hp.le
    calc
      _=((counterDimension m N:ℝ)*Real.exp (-(ε/2)*(N:ℝ)))*
          Real.exp ((N:ℝ)*(w.cost+ε)):=by
        rw[mul_assoc,←Real.exp_add]
        congr 1;congr 1;unfold η;ring
      _≤1*Real.exp ((N:ℝ)*(w.cost+ε)):=mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _≤x:=by
        rw[one_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
  have hRank (f:LabelTuple m N):goodRank w δ f≤K:=by
    apply Nat.le_floor
    exact (goodRank_bound w (Real.exp_pos ((N:ℝ)*(w.cost+η))).le f hgood).trans hpoly
  obtain ⟨L,hL,hout⟩:=goodApprox_prepare w δ hK hRank
  refine ⟨K,hK,hKx,L,hL,?_⟩
  rw[hout]
  have he:=approximate_state_error (N:=N) w δ hγ
  have hm:badMass w δ N≤ε/(2*(2+1/γ)):=
    (badMass_tail w hδ).trans (hN2 N h2).le
  have hbound:γ+(2+1/γ)*badMass w δ N≤ε:=by
    have hcoef:0<2+1/γ:=by positivity
    have hh:=mul_le_mul_of_nonneg_left hm hcoef.le
    have hc:(2+1/γ)*(ε/(2*(2+1/γ)))=ε/2:=by field_simp[hγ.ne',hcoef.ne'] <;> ring
    rw[hc] at hh
    calc
      γ+(2+1/γ)*badMass w δ N≤γ+ε/2:=by exact add_le_add_right hh γ
      _=ε:=by unfold γ;ring
  exact fun E hE=>(he E hE).trans hbound

/-- Exact PPT entanglement cost and exact explicit one-way LOCC
cost for the same physical state, in natural logarithmic units. -/
theorem cross_cost_exact (w:Weights m)(R:ℝ):
    (CostAchievable w R↔w.cost≤R)∧
    (OneWayCostAchievable w R↔w.cost≤R):=by
  have h1:CostAchievable w R↔w.cost≤R:=by
    refine ⟨?_,fun h=>(cross_cost_achieve w h).ppt⟩
    intro h
    by_contra! hR
    exact cost_rate_excludes w hR h
  exact ⟨h1,⟨fun h=>h1.mp h.ppt,cross_cost_achieve w⟩⟩

#print axioms cross_cost_achieve
#print axioms cross_cost_exact
end
end Cross
end General
end PlatypusPPT
