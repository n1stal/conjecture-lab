module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace A38
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- The upper endpoint is exclusive. Each dyadic block contributes
unit total weight at odd positive frequencies. -/
def sideLimit (R:ℕ):ℕ := 2^(R+1)

def sideBlock (k:ℕ):Finset ℕ :=
  (Finset.Ico ((2:ℕ)^k) (2^(k+1))).image (fun u:ℕ=>2*u+1)

def sideWeight (R l:ℕ):ℝ :=
  ∑ k ∈ Finset.range R, if l∈sideBlock k then ((2:ℝ)^k)⁻¹ else 0

def oddS (R:ℕ)(v:ℝ):ℝ :=
  ∑ l ∈ Finset.range (sideLimit R), sideWeight R l * Real.sin ((l:ℝ)*v)

lemma sideBlock_card (k:ℕ):(sideBlock k).card=2^k := by
  unfold sideBlock
  rw [Finset.card_image_of_injective _ (by intro a b h;change 2*a+1=2*b+1 at h;omega),Nat.card_Ico,pow_succ]
  omega

lemma sideBlock_support {R k l:ℕ}(hk:k<R)(hl:l∈sideBlock k):
    0<l ∧ l<sideLimit R ∧ l%2=1 := by
  rcases Finset.mem_image.mp hl with ⟨u,hu,rfl⟩
  have hu' := (Finset.mem_Ico.mp hu).2
  have hp : 2^(k+2)≤2^(R+1) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  unfold sideLimit
  rw [show k+2=(k+1)+1 by omega,pow_succ] at hp
  omega

lemma sideWeight_nonneg (R l:ℕ):0≤sideWeight R l := by
  unfold sideWeight
  apply Finset.sum_nonneg
  intro k hk
  split_ifs <;> positivity

lemma sideWeight_support {R l:ℕ}(h:sideWeight R l≠0):
    0<l ∧ l<sideLimit R ∧ l%2=1 := by
  have hex:∃ k∈Finset.range R,l∈sideBlock k := by
    by_contra hn
    apply h
    unfold sideWeight
    apply Finset.sum_eq_zero
    intro k hk
    exact ite_eq_right (fun hl=>hn ⟨k,hk,hl⟩)
  obtain ⟨k,hk,hl⟩:=hex
  exact sideBlock_support (Finset.mem_range.mp hk) hl

lemma sideWeight_zero_of_even {R l:ℕ}(h:l%2=0):sideWeight R l=0 := by
  by_contra hn
  have hh := (sideWeight_support hn).2.2
  omega

/-- Exact finite regrouping of the dyadic weights, valid for every
summand, including matrix-independent scalar trigonometric coefficients. -/
lemma sum_sideWeight_mul (R:ℕ)(f:ℕ→ℝ):
    (∑ l ∈ Finset.range (sideLimit R),sideWeight R l*f l)=
      ∑ k ∈ Finset.range R,((2:ℝ)^k)⁻¹ *
        ∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)), f (2*u+1) := by
  classical
  unfold sideWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hfilter : (Finset.range (sideLimit R)).filter (fun l=>l∈sideBlock k)=sideBlock k := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h=>h.2,fun h=>⟨(sideBlock_support (Finset.mem_range.mp hk) h).2.1,h⟩⟩
  have hterm (l:ℕ): (if l∈sideBlock k then ((2:ℝ)^k)⁻¹ else 0)*f l =
      if l∈sideBlock k then ((2:ℝ)^k)⁻¹*f l else 0 := by
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [←Finset.sum_filter,hfilter,←Finset.mul_sum]
  unfold sideBlock
  rw [Finset.sum_image]
  intro a ha b hb hab
  change 2*a+1=2*b+1 at hab
  omega

lemma sideWeight_sum (R:ℕ):
    (∑ l ∈ Finset.range (sideLimit R),sideWeight R l)=(R:ℝ) := by
  have h := sum_sideWeight_mul R (fun _=>1)
  simp only [mul_one] at h
  rw [h]
  have hcard (k:ℕ):(Finset.Ico ((2:ℕ)^k) (2^(k+1))).card=2^k := by
    rw [Nat.card_Ico,pow_succ]
    omega
  have hone (k:ℕ):((2:ℝ)^k)⁻¹ *
      (∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)),(1:ℝ))=1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,hcard,Nat.cast_pow,Nat.cast_ofNat]
    exact inv_mul_cancel₀ (by positivity : (2:ℝ)^k≠0)
  simp_rw [hone]
  simp [Finset.sum_const,nsmul_eq_mul]

/-- Elementary all-angle inequality, with no Fourier asymptotic. -/
lemma sin_nat_mul_le (n:ℕ)(v:ℝ):
    |Real.sin ((n:ℝ)*v)|≤(n:ℝ)*|Real.sin v| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he:((n+1:ℕ):ℝ)*v=(n:ℝ)*v+v := by push_cast;ring
    rw [he,Real.sin_add]
    calc
      _ ≤ |Real.sin ((n:ℝ)*v)*Real.cos v|+
          |Real.cos ((n:ℝ)*v)*Real.sin v| := abs_add_le ..
      _ ≤ ((n:ℝ)*|Real.sin v|)*1+1*|Real.sin v| := by
        rw [abs_mul,abs_mul]
        apply add_le_add
        · exact mul_le_mul ih (Real.abs_cos_le_one v) (abs_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((n:ℝ)*v)) (abs_nonneg _)
      _ = _ := by push_cast;ring

def blockTrig (k:ℕ)(v:ℝ):ℝ :=
  ((2:ℝ)^k)⁻¹ * ∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)),
    Real.sin ((2*(u:ℝ)+1)*v)

lemma oddS_blocks (R:ℕ)(v:ℝ):oddS R v=∑ k ∈ Finset.range R,blockTrig k v := by
  unfold oddS
  rw [sum_sideWeight_mul]
  simp only [blockTrig,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]

lemma blockTrig_small (k:ℕ)(v:ℝ):
    |blockTrig k v|≤4*((2:ℝ)^k*|Real.sin v|) := by
  let P:ℝ := (2:ℝ)^k
  have hp:0<P:=by dsimp [P];positivity
  have hc:(Finset.Ico ((2:ℕ)^k) (2^(k+1))).card=2^k := by
    rw [Nat.card_Ico,pow_succ]
    omega
  unfold blockTrig
  change |P⁻¹*(∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)),Real.sin ((2*(u:ℝ)+1)*v))|≤4*(P*|Real.sin v|)
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  have hsum : |∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)),Real.sin ((2*(u:ℝ)+1)*v)|≤
      (∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)),4*(P*|Real.sin v|)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro u hu
    have hu' := (Finset.mem_Ico.mp hu).2
    rw [pow_succ] at hu'
    have hl:2*u+1≤4*2^k := by omega
    have hlr:((2*u+1:ℕ):ℝ)≤4*P := by dsimp [P];exact_mod_cast hl
    have hs:=sin_nat_mul_le (2*u+1) v
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hs hlr
    exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hlr (abs_nonneg (Real.sin v))])
  calc
    _ ≤ P⁻¹*(∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)),4*(P*|Real.sin v|)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,hc,Nat.cast_pow,Nat.cast_ofNat]
      change P⁻¹*(P*(4*(P*|Real.sin v|)))=4*(P*|Real.sin v|)
      rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

lemma sine_block_step (u:ℕ)(v:ℝ):
    2*Real.sin v*Real.sin ((2*(u:ℝ)+1)*v)=
      Real.cos (2*(u:ℝ)*v)-Real.cos (2*((u+1:ℕ):ℝ)*v) := by
  calc
    _ = 2*Real.sin ((2*(u:ℝ)+1)*v)*Real.sin v := by ring
    _ = Real.cos (((2*(u:ℝ)+1)*v)-v)-Real.cos (((2*(u:ℝ)+1)*v)+v) :=
      Real.two_mul_sin_mul_sin _ _
    _ = _ := by
      rw [show ((2*(u:ℝ)+1)*v)-v=2*(u:ℝ)*v by ring,
        show ((2*(u:ℝ)+1)*v)+v=2*((u+1:ℕ):ℝ)*v by push_cast;ring]

lemma sine_block_telescope (a m:ℕ)(v:ℝ):
    2*Real.sin v*(∑ j ∈ Finset.range m,Real.sin ((2*((a+j:ℕ):ℝ)+1)*v))=
      Real.cos (2*(a:ℝ)*v)-Real.cos (2*((a+m:ℕ):ℝ)*v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,ih,sine_block_step]
    rw [show a+(m+1)=a+m+1 by omega]
    ring

lemma blockTrig_large (k:ℕ)(v:ℝ)(ht:0 < |Real.sin v|):
    |blockTrig k v|≤((2:ℝ)^k*|Real.sin v|)⁻¹ := by
  let P:ℝ := (2:ℝ)^k
  let t:ℝ := |Real.sin v|
  have hp:0<P:=by dsimp [P];positivity
  let S:ℝ:=∑ u ∈ Finset.Ico ((2:ℕ)^k) (2^(k+1)),Real.sin ((2*(u:ℝ)+1)*v)
  have htel : 2*Real.sin v*S=
      Real.cos (2*((2^k:ℕ):ℝ)*v)-Real.cos (2*((2^(k+1):ℕ):ℝ)*v) := by
    dsimp [S]
    rw [Finset.sum_Ico_eq_sum_range]
    have hh:2^(k+1)-2^k=2^k := by rw [pow_succ];omega
    rw [hh,sine_block_telescope]
    rw [show (2^k:ℕ)+2^k=2^(k+1) by rw [pow_succ];omega]
  have habs:2*t*|S|≤2 := by
    have he := congrArg abs htel
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at he
    change 2*t*|S|= _ at he
    rw [he]
    have htri : |Real.cos (2*((2^k:ℕ):ℝ)*v)-Real.cos (2*((2^(k+1):ℕ):ℝ)*v)| ≤
        |Real.cos (2*((2^k:ℕ):ℝ)*v)|+|Real.cos (2*((2^(k+1):ℕ):ℝ)*v)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (Real.cos (2*((2^k:ℕ):ℝ)*v)) (-Real.cos (2*((2^(k+1):ℕ):ℝ)*v))
    exact htri.trans (by linarith [Real.abs_cos_le_one (2*((2^k:ℕ):ℝ)*v),
      Real.abs_cos_le_one (2*((2^(k+1):ℕ):ℝ)*v)])
  have hS:|S|≤t⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ ht).mpr
    nlinarith
  change |P⁻¹*S|≤(P*t)⁻¹
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ P⁻¹*t⁻¹ := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hp.le)
    _ = _ := by field_simp [hp.ne',ht.ne'] <;> ring

/-- A bounded telescoping potential for the two dyadic estimates.
It avoids choosing a floor, a logarithm, an infinite series, or an
angle-dependent truncation index. -/
def dyadicBudget (g:ℝ):ℝ := if g≤1 then 8*g else 12-4/g

lemma budget_range {g:ℝ}(hg:0≤g):0≤dyadicBudget g ∧ dyadicBudget g≤12 := by
  unfold dyadicBudget
  by_cases h:g≤1
  · rw [ite_eq_left h]
    constructor <;> linarith
  · rw [ite_eq_right h]
    have hp:0<g:=by linarith
    have h4:4/g≤4 := (div_le_iff₀ hp).mpr (by linarith)
    have h0:0≤4/g:=by positivity
    constructor <;> linarith

lemma blockTrig_budget (k:ℕ)(v:ℝ):
    |blockTrig k v|≤dyadicBudget (2*((2:ℝ)^k*|Real.sin v|))-
      dyadicBudget ((2:ℝ)^k*|Real.sin v|) := by
  let g:ℝ:=(2:ℝ)^k*|Real.sin v|
  have hg:0≤g:=by dsimp [g];positivity
  have hsmall:|blockTrig k v|≤4*g:=blockTrig_small k v
  change |blockTrig k v|≤dyadicBudget (2*g)-dyadicBudget g
  by_cases hl:g≤1/2
  · have h1:g≤1:=by linarith
    have h2:2*g≤1:=by linarith
    rw [dyadicBudget,ite_eq_left h2,dyadicBudget,ite_eq_left h1]
    linarith
  · have hgpos:0<g:=by linarith
    have ht:0 < |Real.sin v| := by
      by_contra hn
      have hz: |Real.sin v|=0:=by linarith [abs_nonneg (Real.sin v)]
      dsimp [g] at hgpos
      rw [hz,mul_zero] at hgpos
      exact (lt_irrefl _ hgpos)
    have hlarge:|blockTrig k v|≤g⁻¹:=blockTrig_large k v ht
    have h2:¬2*g≤1:=by linarith
    by_cases hh:g≤1
    · rw [dyadicBudget,ite_eq_right h2,dyadicBudget,ite_eq_left hh]
      apply hlarge.trans
      have hp:0≤(g-1/2)*(1-g):=mul_nonneg (by linarith) (by linarith)
      have hpoly:0≤12*g-3-8*g^2:=by nlinarith
      rw [←one_div]
      apply (div_le_iff₀ hgpos).mpr
      have hdiv:4/(2*g)*g=2 := by field_simp [hgpos.ne'] <;> ring
      nlinarith [hdiv]
    · rw [dyadicBudget,ite_eq_right h2,dyadicBudget,ite_eq_right hh]
      apply hlarge.trans
      rw [←one_div]
      have hp:g≠0:=hgpos.ne'
      have he:12-4/(2*g)-(12-4/g)=2/g:=by field_simp [hp] <;> ring
      rw [he]
      exact div_le_div_of_nonneg_right (by norm_num) hg

lemma budget_telescopes (R:ℕ)(t:ℝ):
    (∑ k ∈ Finset.range R,(dyadicBudget ((2:ℝ)^(k+1)*t)-dyadicBudget ((2:ℝ)^k*t)))=
      dyadicBudget ((2:ℝ)^R*t)-dyadicBudget t := by
  induction R with
  | zero => simp
  | succ R ih => rw [Finset.sum_range_succ,ih];ring

/-- Uniform finite sine-series bound although total coefficient mass R
is arbitrarily large. Every frequency is odd, all weights nonnegative. -/
theorem oddS_bound (R:ℕ)(v:ℝ):|oddS R v|≤12 := by
  rw [oddS_blocks]
  calc
    _ ≤ ∑ k ∈ Finset.range R,|blockTrig k v|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range R,(dyadicBudget ((2:ℝ)^(k+1)*|Real.sin v|)-
        dyadicBudget ((2:ℝ)^k*|Real.sin v|)) := by
      apply Finset.sum_le_sum
      intro k hk
      have he:((2:ℝ)^(k+1))*|Real.sin v|=2*((2:ℝ)^k*|Real.sin v|) := by rw [pow_succ];ring
      rw [he]
      exact blockTrig_budget k v
    _ = dyadicBudget ((2:ℝ)^R*|Real.sin v|)-dyadicBudget |Real.sin v| := budget_telescopes _ _
    _ ≤ 12 := by
      have h0:0≤dyadicBudget |Real.sin v| := (budget_range (abs_nonneg _)).1
      have h1:dyadicBudget ((2:ℝ)^R*|Real.sin v|)≤12 := (budget_range (by positivity)).2
      linarith

#print axioms sideWeight_support
#print axioms sideWeight_sum
#print axioms oddS_bound
end A38
