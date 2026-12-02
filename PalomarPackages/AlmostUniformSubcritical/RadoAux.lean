module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
@[expose] public section
namespace Rado
open Finset Set Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
variable {K V W I E:Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
variable [AddCommGroup W] [Module K W]

/-- Span of the actual vector options within a finite family of labels. -/
def optionSpan (v:E→V) (A:I→Finset E) (S:Finset I):Submodule K V:=
  S.sup fun i=>span K (v '' (A i:Set E))

lemma optionSpan_mem (v:E→V)(A:I→Finset E)(S:Finset I){i:I}(hi:i∈S){e:E}(he:e∈A i):
    v e∈optionSpan (K:=K) v A S :=
  (Finset.le_sup (f:=fun j=>span K (v '' (A j:Set E))) hi) (subset_span ⟨e,he,rfl⟩)

lemma optionSpan_union [DecidableEq I](v:E→V)(A:I→Finset E)(S T:Finset I):
    optionSpan (K:=K) v A (S∪T)=optionSpan (K:=K) v A S⊔optionSpan (K:=K) v A T:=by
  unfold optionSpan
  exact Finset.sup_union

lemma optionSpan_map (v:E→V)(A:I→Finset E)(S:Finset I)(f:V→ₗ[K] W):
    optionSpan (K:=K) (f∘v) A S=(optionSpan (K:=K) v A S).map f:=by
  classical
  induction S using Finset.induction_on with
  | empty => simp [optionSpan]
  | @insert i S hi ih =>
    unfold optionSpan at ih ⊢
    rw [Finset.sup_insert,Finset.sup_insert,Submodule.map_sup,←ih,Submodule.map_span,Set.image_image]
    rfl

lemma map_rank_loss (T W:Submodule K V):
    finrank K W≤finrank K (W.map T.mkQ)+finrank K T:=by
  let f:=T.mkQ.domRestrict W
  have h:=LinearMap.finrank_range_add_finrank_ker f
  have hr:f.range = W.map T.mkQ:=LinearMap.range_domRestrict _ _
  have hker:∀x:f.ker,(x.val:V)∈T:=by
    intro x
    have h0:=LinearMap.mem_ker.mp x.property
    change T.mkQ (x.val:V)=0 at h0
    have hk:=LinearMap.mem_ker.mpr h0
    rwa [T.ker_mkQ] at hk
  let g:f.ker→ₗ[K] T:={
    toFun:=fun x=>⟨(x.val:V),hker x⟩
    map_add':=by intro x y;rfl
    map_smul':=by intro c x;rfl}
  have hi:Function.Injective g:=by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z:T=>z.val) h
  have hd:=LinearMap.finrank_le_finrank_of_injective hi
  rw [hr] at h
  omega

lemma map_sup_drop (T W:Submodule K V):
    (T⊔W).map T.mkQ=W.map T.mkQ:=by
  simp [Submodule.map_sup]

lemma summap_eq [DecidableEq I]{p:I→Prop}(v:E→V)(A:I→Finset E)
    (B:Finset {i // p i}):
    optionSpan (K:=K) v (fun i:{i//p i}=>A i.val) B=
      optionSpan (K:=K) v A (B.map ⟨Subtype.val,Subtype.val_injective⟩):=by
  classical
  induction B using Finset.induction_on with
  | empty => simp [optionSpan]
  | @insert i B hi ih => simp only [optionSpan,Finset.map_insert,Finset.sup_insert,Function.Embedding.coeFn_mk] at ih ⊢;rw [ih]

lemma indep_join_quotient {I J:Type*} [Fintype I] [Fintype J]
    (T:Submodule K V)(a:I→V)(b:J→V)(ha:LinearIndependent K a)
    (hma:∀i,a i∈T)(hb:LinearIndependent K (T.mkQ∘b)):
    LinearIndependent K (Sum.elim a b):=by
  rw [Fintype.linearIndependent_iff] at ha hb ⊢
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl,Sum.elim_inr] at hc
  have hq:=congrArg T.mkQ hc
  simp only [map_add,map_sum,map_smul,map_zero] at hq
  have hzero:∑i:I,c (Sum.inl i) • T.mkQ (a i)=0:=by
    apply Finset.sum_eq_zero;intro i _
    rw [show T.mkQ (a i)=0 from LinearMap.mem_ker.mp (by rw [T.ker_mkQ];exact hma i),smul_zero]
  rw [hzero,zero_add] at hq
  have hcB:∀j:J,c (Sum.inr j)=0:=hb _ hq
  have hzeroB:∑j:J,c (Sum.inr j) • b j=0:=by
    apply Finset.sum_eq_zero;intro i _
    rw [hcB,zero_smul]
  rw [hzeroB,add_zero] at hc
  have hcA:=ha _ hc
  intro i
  cases i with
  | inl i => exact hcA i
  | inr j => exact hcB j

#print axioms map_rank_loss
#print axioms indep_join_quotient
end
end Rado
