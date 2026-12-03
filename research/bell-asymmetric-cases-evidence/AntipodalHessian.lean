module
public import CornerBell
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ClusterPt
public import Mathlib.Tactic.FunProp

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

/-- The exact local rotation Hessian, with the normalized two-qubit state
parametrized by the same ε as the Born probabilities. -/
def tangentQ (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) : ℝ :=
  (∑ i, (stateZ ε*r i+∑ j,C i j)*(u i)^2) +
  (∑ j, (stateZ ε*s j+∑ i,C i j)*(v j)^2) -
  2*stateX ε*(∑ i,∑ j,C i j*u i*v j)

def normLoss (t x:ℝ) : ℝ := 2*x^2/(1+(t*x)^2)
def normSin (t x:ℝ) : ℝ := 2*x/(1+(t*x)^2)

theorem cos_scaled (t x:ℝ) : cosParam (t*x)=1-t^2*normLoss t x := by
  unfold cosParam normLoss
  field_simp [show 1+(t*x)^2 ≠ 0 by positivity]
  ring

theorem sin_scaled (t x:ℝ) : sinParam (t*x)=t*normSin t x := by
  unfold sinParam normSin
  ring

def scaledLoss (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) (t:ℝ) : ℝ :=
  (∑ i, (stateZ ε*r i+∑ j,C i j)*normLoss t (u i)) +
  (∑ j, (stateZ ε*s j+∑ i,C i j)*normLoss t (v j)) -
  ∑ i, ∑ j,C i j*(t^2*normLoss t (u i)*normLoss t (v j)+stateX ε*normSin t (u i)*normSin t (v j))

theorem exact_scaled_loss (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) (t:ℝ) :
    quantumScore r s C ε (fun _=>0) (fun _=>0) -
      quantumScore r s C ε (fun i=>t*u i) (fun j=>t*v j) = t^2*scaledLoss r s C ε u v t := by
  unfold quantumScore scaledLoss
  simp only [cosParam_zero,sinParam_zero,mul_one,mul_zero,add_zero,cos_scaled,sin_scaled]
  have ha (i:A) : r i*(stateZ ε*(1-t^2*normLoss t (u i))) =
    r i*stateZ ε-t^2*(stateZ ε*r i*normLoss t (u i)) := by ring
  have hb (j:B) : s j*(stateZ ε*(1-t^2*normLoss t (v j))) =
    s j*stateZ ε-t^2*(stateZ ε*s j*normLoss t (v j)) := by ring
  have hc (i:A) (j:B) : C i j*((1-t^2*normLoss t (u i))*(1-t^2*normLoss t (v j))+
      stateX ε*(t*normSin t (u i))*(t*normSin t (v j))) =
    C i j-t^2*(C i j*normLoss t (u i))-t^2*(C i j*normLoss t (v j))+
      t^2*(C i j*(t^2*normLoss t (u i)*normLoss t (v j)+stateX ε*normSin t (u i)*normSin t (v j))) := by ring
  simp_rw [ha,hb,hc,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [show (∑ i,∑ j,C i j*normLoss t (u i)) = ∑ i,(∑ j,C i j)*normLoss t (u i) by
      simp [Finset.sum_mul]]
  rw [show (∑ i,∑ j,C i j*normLoss t (v j)) = ∑ j,(∑ i,C i j)*normLoss t (v j) by
      rw [Finset.sum_comm]; simp [Finset.sum_mul]]
  simp_rw [add_mul,Finset.sum_add_distrib]
  simp_rw [show ∀ x:ℝ,x*stateZ ε=stateZ ε*x by intro;ring]
  ring

@[fun_prop] theorem normLoss_cont (x:ℝ) : Continuous (fun t:ℝ=>normLoss t x) := by
  unfold normLoss
  fun_prop (disch:=intro; positivity)

@[fun_prop] theorem normSin_cont (x:ℝ) : Continuous (fun t:ℝ=>normSin t x) := by
  unfold normSin
  fun_prop (disch:=intro; positivity)

theorem scaledLoss_cont (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) : Continuous (scaledLoss r s C ε u v) := by
  unfold scaledLoss
  fun_prop

theorem scaledLoss_zero (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) :
    scaledLoss r s C ε u v 0 = 2*tangentQ r s C ε u v := by
  unfold scaledLoss tangentQ
  simp [normLoss,normSin]
  simp_rw [show ∀ (a b c:ℝ), a*(2*b)*c=2*(a*b*c) by intros;ring,
    show ∀ (a b:ℝ), a*(2*b)=2*(a*b) by intros;ring,←Finset.mul_sum]
  rw [show (∑ i,∑ j,C i j*(stateX ε*u i*v j)) =
      stateX ε*(∑ i,∑ j,C i j*u i*v j) by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring]
  ring

/-- Nonviolation by the concrete Born family implies every exact Hessian is
positive semidefinite. This is a necessary condition, not a sufficiency claim. -/
theorem no_advantage_tangentQ (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (K : ℝ) (ε : ℝ) (_hε:0<ε)
    (hplus : classicalScore r s C (fun _=>1) (fun _=>1)=K)
    (hminus : classicalScore r s C (fun _=>-1) (fun _=>-1)=K)
    (hno:∀ a b,K≥bornScore r s C ε a b)
    (u:A→ℝ) (v:B→ℝ) : 0≤tangentQ r s C ε u v := by
  have hnn : ∀ t:ℝ,t≠0 → 0≤scaledLoss r s C ε u v t := by
    intro t ht
    have h:=hno (fun i=>t*u i) (fun j=>t*v j)
    rw [bornScore_eq] at h
    have hEq:=exact_scaled_loss r s C ε u v t
    rw [reference_score r s C K ε hplus hminus] at hEq
    have hp : 0<t^2 := sq_pos_of_ne_zero ht
    exact nonneg_of_mul_nonneg_right (by linarith : 0≤t^2*scaledLoss r s C ε u v t) hp
  have hc : IsClosed {t:ℝ|0≤scaledLoss r s C ε u v t} :=
    isClosed_le continuous_const (scaledLoss_cont r s C ε u v)
  have hs : ({0}ᶜ:Set ℝ) ⊆ {t:ℝ|0≤scaledLoss r s C ε u v t} := by
    intro t ht
    exact hnn t ht
  have hz : (0:ℝ)∈closure ({0}ᶜ:Set ℝ) := dense_compl_singleton 0 0
  have h0:=hc.closure_subset_iff.mpr hs hz
  change 0≤scaledLoss r s C ε u v 0 at h0
  rw [scaledLoss_zero] at h0
  linarith

/-- Pure scalar kernel perturbation. If a quadratic tangent expression
stays nonnegative for both sides of ε=1 and vanishes there, the linear
imbalance coefficient is zero. -/
theorem imbalance_linear_zero (a b:ℝ)
    (h:∀ ε:ℝ,0<ε → 0≤(ε-1)^2*a+(1-ε^2)*b) : b=0 := by
  by_contra hb
  let d := |a|+|b|+1
  have hd : 0<d := by dsimp [d]; positivity
  have hbd : |b|<d := by dsimp [d]; linarith [abs_nonneg a]
  let ε := 1+b/d
  have hε:0<ε := by
    dsimp [ε]
    have hneg : -d<b := by linarith [neg_abs_le b]
    have hdiv : -(1:ℝ)<b/d := (lt_div_iff₀ hd).2 (by simpa using hneg)
    linarith
  have hq:=h ε hε
  have heq : (ε-1)^2*a+(1-ε^2)*b = b^2/d^2*(a-b-2*d) := by
    dsimp [ε]; field_simp [ne_of_gt hd]; ring
  rw [heq] at hq
  have hneg : a-b-2*d<0 := by
    dsimp [d]; linarith [le_abs_self a,neg_abs_le b,abs_nonneg a,abs_nonneg b]
  exact (not_lt_of_ge hq) (mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero (ne_of_gt hd))) hneg)

def marginQ (r:A→ℝ) (s:B→ℝ) (u:A→ℝ) (v:B→ℝ) : ℝ :=
  (∑ i,r i*(u i)^2)+(∑ j,s j*(v j)^2)
def degreeQ (C:A→B→ℝ) (u:A→ℝ) (v:B→ℝ) : ℝ :=
  (∑ i,(∑ j,C i j)*(u i)^2)+(∑ j,(∑ i,C i j)*(v j)^2)
def crossQ (C:A→B→ℝ) (u:A→ℝ) (v:B→ℝ) : ℝ :=
  ∑ i,∑ j,C i j*u i*v j

theorem tangent_decomp (r:A→ℝ) (s:B→ℝ) (C:A→B→ℝ) (ε:ℝ)
    (u:A→ℝ) (v:B→ℝ) :
    tangentQ r s C ε u v = degreeQ C u v + stateZ ε*marginQ r s u v -
      2*stateX ε*crossQ C u v := by
  unfold tangentQ degreeQ marginQ crossQ
  simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

/-- For every null vector of the maximally entangled tangent form, all
partially entangled no-advantage bounds force the compressed diagonal-marginal
quadratic form to vanish. Polarization gives the full kernel matrix identity. -/
theorem no_advantage_kernel_margin (r:A→ℝ) (s:B→ℝ) (C:A→B→ℝ) (K:ℝ)
    (hplus:classicalScore r s C (fun _=>1) (fun _=>1)=K)
    (hminus:classicalScore r s C (fun _=>-1) (fun _=>-1)=K)
    (hno:∀ ε:ℝ,0<ε → ∀ u v,bornScore r s C ε u v≤K)
    (u:A→ℝ) (v:B→ℝ) (hker:tangentQ r s C 1 u v=0) :
    marginQ r s u v=0 := by
  rw [tangent_decomp] at hker
  norm_num [stateZ,stateX] at hker
  apply imbalance_linear_zero (degreeQ C u v)
  intro ε hε
  have hq:=no_advantage_tangentQ r s C K ε hε hplus hminus (hno ε hε) u v
  rw [tangent_decomp] at hq
  have hden:0<1+ε^2 := by positivity
  have hEq : tangentQ r s C ε u v =
      ((ε-1)^2*degreeQ C u v+(1-ε^2)*marginQ r s u v)/(1+ε^2) := by
    rw [tangent_decomp]
    unfold stateX stateZ
    field_simp [ne_of_gt hden]
    linarith [congrArg (fun x:ℝ=>ε*x) hker]
  have hh:=no_advantage_tangentQ r s C K ε hε hplus hminus (hno ε hε) u v
  rw [hEq] at hh
  simpa using (le_div_iff₀ hden).mp hh

#print axioms no_advantage_tangentQ
#print axioms no_advantage_kernel_margin
end
end GillBell
