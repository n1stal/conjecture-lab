module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace Cardoso
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
open Finset
variable {V : Type*} [fV : Fintype V] [dV : DecidableEq V]

def supported (S : Finset V) (x : V→ℝ) : Prop :=
  ∀ u ∉ S, x u = 0

def adjAction (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (x : V→ℝ) (u : V) : ℝ :=
  ∑ v, if G.Adj u v then x v else 0

def qform (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (x : V→ℝ) : ℝ :=
  ∑ u, x u * adjAction G x u

/-- Least eigenvalue of the adjacency matrix on the induced graph S.
A nonzero supported eigenvector certifies attainment; the Rayleigh
lower bound certifies no smaller eigenvalue. -/
def leastOn (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (S : Finset V) (lam : ℝ) : Prop :=
  (∃ x : V→ℝ, supported S x ∧ x ≠ 0 ∧ ∀ u ∈ S, adjAction G x u = lam * x u) ∧
  ∀ x : V→ℝ, supported S x → lam * ∑ u, (x u)^2 ≤ qform G x

def objective (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (τ : ℝ) (x : V→ℝ) : ℝ :=
  2*(∑ u, x u) - (∑ u, (x u)^2) - qform G x / τ

/-- Attained optimal value of Cardoso's convex QP, zero extending
vectors on S. This works over the real vector space without compactness
claims because the witness and global inequality are explicit. -/
def valueOn (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (S : Finset V) (τ ν : ℝ) : Prop :=
  (∃ x : V→ℝ, supported S x ∧ (∀ u, 0≤x u) ∧ objective G τ x = ν) ∧
  ∀ x : V→ℝ, supported S x → (∀ u, 0≤x u) → objective G τ x ≤ ν

def stableCard (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u∈S, ∀ v∈S, ¬ G.Adj u v

/-- Source convex-QP graph: its independence number equals the attained
quadratic optimum at minus the actual least adjacency eigenvalue. -/
def IsQGraph (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] : Prop :=
  ∃ τ : ℝ, 0<τ ∧ leastOn G univ (-τ) ∧ valueOn G univ τ (G.indepNum : ℝ)

theorem stable_iff_indep (G : SimpleGraph V) (S : Finset V) :
    stableCard G S ↔ G.IsIndepSet (S : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv _
    exact h u hu v hv
  · intro h u hu v hv ha
    exact h hu hv (G.ne_of_adj ha) ha

theorem eigen_qform (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] {S : Finset V}
    {x : V→ℝ} {lam : ℝ} (hs : supported S x)
    (he : ∀ u∈S,adjAction G x u=lam*x u) :
    qform G x=lam*(∑ u,(x u)^2) := by
  unfold qform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u∈S
  · rw [he u hu]
    ring
  · simp [hs u hu]

theorem sq_sum_pos {x : V→ℝ} (hx : x≠0) : 0 < ∑ u,(x u)^2 := by
  obtain ⟨u,hu⟩ : ∃ u,x u≠0 := by
    by_contra! h
    exact hx (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hu) (Finset.single_le_sum (fun i _=>sq_nonneg (x i))
    (Finset.mem_univ u))

theorem least_unique (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] {S : Finset V} {a b : ℝ}
    (ha : leastOn G S a) (hb : leastOn G S b) : a=b := by
  obtain ⟨⟨x,hs,hx,he⟩,ha'⟩ := ha
  obtain ⟨⟨y,ht,hy,hf⟩,hb'⟩ := hb
  have Hx := hb' x hs
  rw [eigen_qform G hs he] at Hx
  have Hy := ha' y ht
  rw [eigen_qform G ht hf] at Hy
  exact le_antisymm (le_of_mul_le_mul_right Hy (sq_sum_pos hy))
    (le_of_mul_le_mul_right Hx (sq_sum_pos hx))

theorem value_unique (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] {S : Finset V} {τ a b : ℝ}
    (ha : valueOn G S τ a) (hb : valueOn G S τ b) : a=b := by
  obtain ⟨⟨x,hs,hx,he⟩,ha'⟩ := ha
  obtain ⟨⟨y,ht,hy,hf⟩,hb'⟩ := hb
  exact le_antisymm (he ▸ hb' x hs hx) (hf ▸ ha' y ht hy)


end
namespace MatchingReduction
noncomputable section
open Finset
universe u v
variable {E : Type u} {P : Type v} [fE : Fintype E] [dE : DecidableEq E] [fP : Fintype P] [dP : DecidableEq P]
set_option linter.unusedSectionVars false

/-- The cubic linear 3-dimensional matching input, with equal labeled
coordinate parts P and tuples indexed by E. Fibers have exactly three
tuples and two distinct coordinates determine a tuple. -/
structure Instance (E : Type u) (P : Type v) [fE : Fintype E] [dE : DecidableEq E] [fP : Fintype P] [dP : DecidableEq P] where
  coord : Fin 3 → E → P
  linear : ∀ a b : Fin 3, a≠b → ∀ u v, coord a u=coord a v → coord b u=coord b v → u=v
  fibers : ∀ a p, (univ.filter fun e => coord a e=p).card=3
  nonempty : 0 < Fintype.card P

namespace Instance
variable (I : Instance E P)

def conflict : SimpleGraph E where
  Adj u v := u≠v ∧ ∃ a : Fin 3, I.coord a u=I.coord a v
  symm := ⟨by
    intro u v h
    obtain ⟨huv,a,ha⟩ := h
    exact ⟨Ne.symm huv,a,ha.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel I.conflict.Adj := fun _u _v => inferInstanceAs (Decidable (_ ∧ _))

def fiberSum (x : E→ℝ) (a : Fin 3) (p : P) : ℝ :=
  ∑ e, if I.coord a e=p then x e else 0

theorem hits (x : E→ℝ) (u v : E) :
    (∑ a : Fin 3, if I.coord a v=I.coord a u then x v else 0) =
      if u=v then 3*x u else if I.conflict.Adj u v then x v else 0 := by
  by_cases huv : u=v
  · subst v
    simp
  · by_cases h : I.conflict.Adj u v
    · have hh:=h
      obtain ⟨_,a,ha⟩:=hh
      have hone : ∀ b : Fin 3,b≠a→I.coord b v≠I.coord b u := by
        intro b hb he
        exact huv (I.linear a b (Ne.symm hb) u v ha he.symm)
      rw [ite_eq_right huv,ite_eq_left h,Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ hb
        simp [hone b hb]
      · simp
    · have hno : ∀ a : Fin 3,I.coord a v≠I.coord a u := fun a he=>h ⟨huv,a,he.symm⟩
      simp [huv,h,hno]

theorem incidence_action (x : E→ℝ) (u : E) :
    ∑ a : Fin 3,I.fiberSum x a (I.coord a u)=3*x u+adjAction I.conflict x u := by
  unfold fiberSum adjAction
  rw [Finset.sum_comm]
  simp only [hits]
  calc
    _ = ∑ v,((if u=v then 3*x u else 0)+(if I.conflict.Adj u v then x v else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h:u=v
      · subst v
        simp
      · simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem incidence_square (x : E→ℝ) :
    (∑ a : Fin 3,∑ p : P,(I.fiberSum x a p)^2) =
      3*(∑ e,(x e)^2)+qform I.conflict x := by
  calc
    _ = ∑ a : Fin 3,∑ p : P,∑ e,(if I.coord a e=p then x e else 0)*I.fiberSum x a p := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_mul]
      simp [fiberSum,pow_two]
    _ = ∑ a : Fin 3,∑ e,∑ p : P,(if I.coord a e=p then x e else 0)*I.fiberSum x a p := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a : Fin 3,∑ e,x e*I.fiberSum x a (I.coord a e) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro e _
      simp [ite_mul]
    _ = ∑ e,x e*∑ a : Fin 3,I.fiberSum x a (I.coord a e) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [incidence_action,mul_add,Finset.sum_add_distrib]
      unfold qform
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

theorem sum_fibers (x : E→ℝ) (a : Fin 3) :
    ∑ p : P,I.fiberSum x a p=∑ e,x e := by
  unfold fiberSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp

theorem constant_fiber (c : ℝ) (a : Fin 3) (p : P) :
    I.fiberSum (fun _=>c) a p=3*c := by
  unfold fiberSum
  rw [← Finset.sum_filter,Finset.sum_const,I.fibers]
  simp

include I in
theorem tuple_card : Fintype.card E=3*Fintype.card P := by
  have H := I.sum_fibers (fun _=> (1:ℝ)) 0
  simp_rw [I.constant_fiber] at H
  simp at H
  exact_mod_cast (by linarith : (Fintype.card E:ℝ)=3*(Fintype.card P:ℝ))

def incidence : (E→ℝ) →ₗ[ℝ] (Fin 3 × P→ℝ) where
  toFun x z := I.fiberSum x z.1 z.2
  map_add' x y := by
    funext z
    unfold fiberSum
    change (∑ e,if I.coord z.1 e=z.2 then x e+y e else 0)=(∑ e,if I.coord z.1 e=z.2 then x e else 0)+(∑ e,if I.coord z.1 e=z.2 then y e else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp_all
  map_smul' c x := by
    funext z
    unfold fiberSum
    change (∑ e,if I.coord z.1 e=z.2 then c*x e else 0)=c*(∑ e,if I.coord z.1 e=z.2 then x e else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp_all

theorem incidence_not_surjective : ¬ Function.Surjective I.incidence := by
  intro h
  let target : Fin 3 × P→ℝ := fun z=>if z.1=0 then 1 else 0
  obtain ⟨x,hx⟩:=h target
  have h0 := I.sum_fibers x 0
  have h1 := I.sum_fibers x 1
  have hf (a:Fin 3) (p:P) : I.fiberSum x a p = target (a,p) := congrFun hx (a,p)
  simp_rw [hf] at h0 h1
  simp [target] at h0 h1
  have hpos : (0:ℝ)<Fintype.card P := by exact_mod_cast I.nonempty
  linarith

theorem incidence_kernel : ∃ x : E→ℝ, x≠0 ∧ ∀ a p,I.fiberSum x a p=0 := by
  have hdim : Module.finrank ℝ (E→ℝ)=Module.finrank ℝ (Fin 3 × P→ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,I.tuple_card]
    simp
  have hn : ¬Function.Injective I.incidence := fun hi=>I.incidence_not_surjective
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩:=hn
  refine ⟨x-y,sub_ne_zero.mpr hne,?_⟩
  have hsub : I.incidence (x-y)=0 := by rw [map_sub,hxy,sub_self]
  intro a p
  exact congrFun hsub (a,p)

theorem least_three : leastOn I.conflict univ (-3) := by
  obtain ⟨x,hx,hf⟩:=I.incidence_kernel
  refine ⟨⟨x,by simp [supported],hx,?_⟩,?_⟩
  · intro u _
    have h:=I.incidence_action x u
    simp [hf] at h
    linarith
  · intro y _
    have h : 0≤∑ a : Fin 3,∑ p : P,(I.fiberSum y a p)^2 :=
      Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    rw [I.incidence_square] at h
    linarith

theorem objective_square (x : E→ℝ) :
    objective I.conflict 3 x =
      (Fintype.card P:ℝ)-(∑ a : Fin 3,∑ p:P,(I.fiberSum x a p-1)^2)/3 := by
  have hs:=I.incidence_square x
  have h₁ : (∑ a : Fin 3,∑ p:P,I.fiberSum x a p)=3*(∑ e,x e) := by
    simp_rw [sum_fibers]
    simp
  have h₂ : (∑ _a : Fin 3,∑ _p:P,(1:ℝ))=3*(Fintype.card P) := by simp
  have h₃ : (∑ a : Fin 3,∑ p:P,(I.fiberSum x a p-1)^2)=
      (∑ a : Fin 3,∑ p:P,(I.fiberSum x a p)^2)-2*(∑ a : Fin 3,∑ p:P,I.fiberSum x a p)+
      (∑ _a : Fin 3,∑ _p:P,(1:ℝ)) := by
    simp_rw [show ∀z:ℝ,(z-1)^2=z^2-2*z+1 by intro z;ring,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [h₃,hs,h₁,h₂,objective]
  ring

theorem value_card : valueOn I.conflict univ 3 (Fintype.card P) := by
  refine ⟨⟨fun _=>1/3,by simp[supported],fun _=>by norm_num,?_⟩,?_⟩
  · rw [I.objective_square]
    simp [I.constant_fiber]
  · intro x _ _
    rw [I.objective_square]
    have h : 0≤∑ a : Fin 3,∑ p:P,(I.fiberSum x a p-1)^2 :=
      Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    linarith

def IsMatching (S : Finset E) : Prop :=
  ∀ u∈S,∀ v∈S,u≠v→∀ a:Fin 3,I.coord a u≠I.coord a v

def PerfectMatching : Prop :=
  ∃ S : Finset E, I.IsMatching S ∧ S.card=Fintype.card P

theorem matching_stable (S:Finset E) : I.IsMatching S ↔ stableCard I.conflict S := by
  constructor
  · intro h u hu v hv ha
    obtain ⟨hn,a,he⟩:=ha
    exact h u hu v hv hn a he
  · intro h u hu v hv hn a he
    exact h u hu v hv ⟨hn,a,he⟩

theorem matching_card_le {S:Finset E} (h:I.IsMatching S) : S.card≤Fintype.card P := by
  have hi : Set.InjOn (I.coord 0) (↑S:Set E) := by
    intro u hu v hv he
    by_contra hn
    exact h u hu v hv hn 0 he
  rw [←Finset.card_image_of_injOn hi]
  exact Finset.card_le_univ _

theorem indep_le : I.conflict.indepNum≤Fintype.card P := by
  obtain ⟨S,hS⟩:=I.conflict.maximumIndepSet_exists
  rw [←I.conflict.maximumIndepSet_card_eq_indepNum S hS]
  exact I.matching_card_le ((I.matching_stable S).mpr ((stable_iff_indep _ _).mpr hS.isIndepSet))

theorem matching_iff_q : IsQGraph I.conflict ↔ I.PerfectMatching := by
  constructor
  · rintro ⟨t,_,ht,hv⟩
    have hL:=least_unique I.conflict ht I.least_three
    have ht3 : t=3 := by linarith
    subst t
    have hv' := value_unique I.conflict hv I.value_card
    have hα : I.conflict.indepNum=Fintype.card P := by exact_mod_cast hv'
    obtain ⟨S,hS⟩:=I.conflict.maximumIndepSet_exists
    exact ⟨S,(I.matching_stable S).mpr ((stable_iff_indep _ _).mpr hS.isIndepSet),
      (I.conflict.maximumIndepSet_card_eq_indepNum S hS).trans hα⟩
  · rintro ⟨S,hS,hc⟩
    have hi := (stable_iff_indep _ _).mp ((I.matching_stable S).mp hS)
    have hb:=hi.card_le_indepNum
    have he := le_antisymm I.indep_le (hc ▸ hb)
    exact ⟨3,by norm_num,I.least_three,he ▸ I.value_card⟩

theorem conflict_regular (u:E) : (univ.filter (I.conflict.Adj u)).card=6 := by
  have h:=I.incidence_action (fun _=>1) u
  simp_rw [I.constant_fiber] at h
  norm_num at h
  have hdeg : adjAction I.conflict (fun _=>1) u=((univ.filter (I.conflict.Adj u)).card:ℝ) := by
    unfold adjAction
    rw [←Finset.sum_filter]
    simp
  rw [hdeg] at h
  exact_mod_cast (show ((univ.filter (I.conflict.Adj u)).card:ℝ)=6 by linarith)

theorem reduction_parameters :
    Fintype.card E=3*Fintype.card P ∧
    (∀ u:E, (univ.filter (I.conflict.Adj u)).card=6) ∧
    leastOn I.conflict univ (-3) ∧
    valueOn I.conflict univ 3 (Fintype.card P) ∧
    (IsQGraph I.conflict ↔ I.PerfectMatching) :=
  ⟨I.tuple_card,I.conflict_regular,I.least_three,I.value_card,I.matching_iff_q⟩

end Instance
end
end MatchingReduction
end Cardoso

#print axioms Cardoso.MatchingReduction.Instance.reduction_parameters
