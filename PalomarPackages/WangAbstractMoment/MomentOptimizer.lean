module
public import MomentFiniteCore
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
namespace WangMomentSharp
open Set Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [hFI : Fintype I] [hDI : DecidableEq I]

def momentSquareSum (x:I→ℝ):ℝ:=∑i,x i^2

def momentObjective (τ:I)(x:I→ℝ):ℝ:=x τ*(x τ-1)/momentSquareSum x

def MomentFeasible (k:ℕ)(τ:I)(x:I→ℝ):Prop:=
    (∀i,-1≤x i) ∧ (∃i,x i = -1) ∧ 1≤x τ ∧
      ∀j:Fin k, ∑i,(x i)^(2*j.val+3)=0

def MomentOptimizer (k:ℕ)(τ:I)(x:I→ℝ):Prop:=
  MomentFeasible k τ x ∧ ∀y:I→ℝ,MomentFeasible k τ y→momentObjective τ y≤momentObjective τ x

lemma feasible_square_pos {k:ℕ}{τ:I}{x:I→ℝ}(h:MomentFeasible k τ x):
    0<momentSquareSum x:=by
  obtain ⟨i,hi⟩:=h.2.1
  have h':x i^2≤momentSquareSum x:= Finset.single_le_sum (f:=fun i=>x i^2)
    (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  rw [hi] at h'
  nlinarith

lemma feasible_upper_bound {k:ℕ}{τ:I}{x:I→ℝ}(hk:0<k)(h:MomentFeasible k τ x)(i:I):
    x i≤(Fintype.card I:ℝ):=by
  have hcube:∑j,x j^3=0:=h.2.2.2 ⟨0,hk⟩
  have hnonneg (j:I):0≤x j^3+1:=by
    have h' := (Odd.pow_le_pow (show Odd (3:ℕ) by decide)).mpr (h.1 j)
    norm_num at h'
    linarith
  have hi:x i^3+1≤∑j,(x j^3+1):=Finset.single_le_sum (fun j _=>hnonneg j) (mem_univ i)
  rw [Finset.sum_add_distrib,hcube,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,zero_add] at hi
  by_contra! hbig
  let : Nonempty I:=⟨τ⟩
  have hc:(1:ℝ)≤Fintype.card I:=by exact_mod_cast Fintype.card_pos (α:=I)
  have hh: (Fintype.card I:ℝ)<x i^3:=lt_of_lt_of_le hbig (by simpa using (pow_le_pow_right₀ (show 1≤x i by linarith) (show (1:ℕ)≤3 by decide)))
  linarith

lemma feasible_isClosed (k:ℕ)(τ:I):IsClosed {x:I→ℝ|MomentFeasible k τ x}:=by
  have h1:IsClosed {x:I→ℝ|∀i,-1≤x i}:=by
    rw [show {x:I→ℝ|∀i,-1≤x i}=⋂i,{x:I→ℝ|-1≤x i} by ext x;simp]
    exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)
  have h2:IsClosed {x:I→ℝ|∃i,x i = -1}:=by
    rw [show {x:I→ℝ|∃i,x i = -1}=⋃i,{x:I→ℝ|x i = -1} by ext x;simp]
    exact isClosed_iUnion_of_finite fun i=>isClosed_eq (continuous_apply i) continuous_const
  have h3:IsClosed {x:I→ℝ|1≤x τ}:=
    isClosed_le continuous_const (continuous_apply τ)
  have h4:IsClosed {x:I→ℝ|∀j:Fin k,∑i,x i^(2*j.val+3)=0}:=by
    rw [show {x:I→ℝ|∀j:Fin k,∑i,x i^(2*j.val+3)=0}=
      ⋂j:Fin k,{x:I→ℝ|∑i,x i^(2*j.val+3)=0} by ext x;simp]
    apply isClosed_iInter
    intro j
    apply isClosed_eq (continuous_finsetSum _ (fun i _=>(continuous_apply i).pow _)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma feasible_isCompact {k:ℕ}(hk:0<k)(τ:I):
    IsCompact {x:I→ℝ|MomentFeasible k τ x}:=by
  have hbox: IsCompact (Set.pi Set.univ (fun _ : I=>Set.Icc (-1:ℝ) (Fintype.card I:ℝ))):=
    isCompact_univ_pi (fun _=>isCompact_Icc)
  refine hbox.of_isClosed_subset (feasible_isClosed k τ) ?_
  intro x hx i _
  exact ⟨hx.1 i,feasible_upper_bound hk hx i⟩

lemma objective_continuousOn (k:ℕ)(τ:I):
    ContinuousOn (momentObjective τ) {x:I→ℝ|MomentFeasible k τ x}:=by
  apply ContinuousOn.div
  · exact ((continuous_apply τ).mul ((continuous_apply τ).sub continuous_const)).continuousOn
  · exact (continuous_finsetSum _ (fun i _=>(continuous_apply i).pow _)).continuousOn
  · intro x hx
    exact ne_of_gt (feasible_square_pos hx)

/-- Finite-length normalized objective admits a genuine global maximizer. -/
theorem exists_momentOptimizer {k:ℕ}(hk:0<k)(τ:I)(x:I→ℝ)
    (hx:MomentFeasible k τ x):∃y:I→ℝ,MomentOptimizer k τ y ∧
      momentObjective τ x≤momentObjective τ y:=by
  obtain ⟨y,hy,hm⟩:=(feasible_isCompact hk τ).exists_isMaxOn ⟨x,hx⟩ (objective_continuousOn k τ)
  exact ⟨y,⟨hy,fun z hz=>hm hz⟩,hm hx⟩

lemma objective_positive_top {k:ℕ}{τ:I}{x:I→ℝ}(h:MomentFeasible k τ x)
    (hc:0<momentObjective τ x):1<x τ:=by
  have hp:=feasible_square_pos h
  have H:0<x τ*(x τ-1):= (div_pos_iff_of_pos_right hp).mp hc
  have htop:=h.2.2.1
  nlinarith

theorem optimizer_top {k:ℕ}{τ:I}{x:I→ℝ}(h:MomentOptimizer k τ x)(i:I):
    x i≤x τ:=by
  by_contra! hi
  let e:=Equiv.swap i τ
  let y:=x∘e
  have hne:i≠τ:=fun h=>by simp [h] at hi
  have htop:y τ=x i:=by simp [y,e,Equiv.swap_apply_right]
  have hy:MomentFeasible k τ y:=by
    refine ⟨fun j=>h.1.1 (e j),?_,?_,?_⟩
    · obtain ⟨j,hj⟩:=h.1.2.1
      exact ⟨e.symm j,by simpa [y] using hj⟩
    · rw [htop];linarith [h.1.2.2.1]
    · intro j
      change ∑i',x (e i')^(2*j.val+3)=0
      rw [Equiv.sum_comp e (fun i'=>x i'^(2*j.val+3))]
      exact h.1.2.2.2 j
  have hsq:momentSquareSum y=momentSquareSum x:=Equiv.sum_comp e (fun i'=>x i'^2)
  have hm:=h.2 y hy
  unfold momentObjective at hm
  rw [htop,hsq,div_le_div_iff_of_pos_right (feasible_square_pos h.1)] at hm
  have hr:x τ≥1:=h.1.2.2.1
  nlinarith

#print axioms exists_momentOptimizer
#print axioms optimizer_top
end
end WangMomentSharp
