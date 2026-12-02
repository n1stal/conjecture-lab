module
public import VectorRado
public import Mathlib.LinearAlgebra.Pi
@[expose] public section
namespace RecskiRank
open Set Finset Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
variable {K E V1 V2 W : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup V1] [Module K V1] [Module.Finite K V1]
variable [AddCommGroup V2] [Module K V2] [Module.Finite K V2]
variable [AddCommGroup W] [Module K W] [Module.Finite K W]

def vrank {V : Type*} [AddCommGroup V] [Module K V] (u:E→V) (X:Set E) : ℕ :=
  finrank K (span K (u '' X))

def pure (u1:E→V1) (u2:E→V2) (e:E) (b:Bool) : V1×V2 :=
  if b then (0,u2 e) else (u1 e,0)

def unionIndependent (u1:E→V1) (u2:E→V2) (X:Set E) : Prop :=
  ∃ a:↥X→Bool, LinearIndependent K (fun e=>pure u1 u2 e.val (a e))

lemma finrank_prod_sub (U : Submodule K V1) (V : Submodule K V2) :
    finrank K ↥(U.prod V)=finrank K U+finrank K V := by
  let e : ↥(U.prod V) ≃ₗ[K] (U×V) :=
    { toFun:=fun x=> (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      invFun:=fun x=>⟨(x.1.val,x.2.val),⟨x.1.property,x.2.property⟩⟩
      left_inv:=by intro x;cases x;rfl
      right_inv:=by intro x;rcases x with ⟨⟨x,hx⟩,⟨y,hy⟩⟩;rfl
      map_add':=by intro x y;rfl
      map_smul':=by intro c x;rfl }
  rw [e.finrank_eq,Module.finrank_prod]

def options (d:ℕ) (e:E) : Finset ((E×Bool)⊕Fin d) :=
  {Sum.inl (e,false),Sum.inl (e,true)} ∪ (Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩)

def optionVec (u1:E→V1) (u2:E→V2) (d:ℕ) :
    ((E×Bool)⊕Fin d) → (V1×V2)×(Fin d→K) :=
  Sum.elim (fun p=>(pure u1 u2 p.1 p.2,0)) (fun j=>(0,Pi.single j 1))

lemma optionSpan_lower (u1:E→V1) (u2:E→V2) (d:ℕ) (S:Finset E) (hS:S.Nonempty) :
    vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E)+d ≤
    finrank K (Rado.optionSpan (K:=K) (optionVec (K:=K) u1 u2 d) (options d) S) := by
  classical
  let U:=span K (u1 '' (S:Set E))
  let V:=span K (u2 '' (S:Set E))
  let T:=Rado.optionSpan (K:=K) (optionVec (K:=K) u1 u2 d) (options d) S
  have hle : (U.prod V).prod (⊤ : Submodule K (Fin d→K)) ≤ T := by
    rw [Submodule.prod_le_iff]
    constructor
    · rw [Submodule.map_le_iff_le_comap,Submodule.prod_le_iff]
      constructor
      · rw [Submodule.map_le_iff_le_comap]
        apply span_le.mpr
        rintro _ ⟨e,he,rfl⟩
        change ((u1 e,0),0)∈T
        have h := Rado.optionSpan_mem (K:=K) (optionVec (K:=K) u1 u2 d) (options d) S he
          (e:=Sum.inl (e,false)) (by simp [options])
        exact h
      · rw [Submodule.map_le_iff_le_comap]
        apply span_le.mpr
        rintro _ ⟨e,he,rfl⟩
        change ((0,u2 e),0)∈T
        have h := Rado.optionSpan_mem (K:=K) (optionVec (K:=K) u1 u2 d) (options d) S he
          (e:=Sum.inl (e,true)) (by simp [options])
        exact h
    · rw [Submodule.map_le_iff_le_comap]
      intro x hx
      change ((0,0),x)∈T
      obtain ⟨e,he⟩:=hS
      have h := fun j:Fin d => Rado.optionSpan_mem (K:=K) (optionVec (K:=K) u1 u2 d) (options d) S he
        (e:=Sum.inr j) (by simp [options])
      have h' : ∀j:Fin d,(((0:V1),(0:V2)),Pi.single j (x j))∈T := by
        intro j
        have H:=T.smul_mem (x j) (h j)
        change ((0:V1×V2),Pi.single j (x j))∈T
        simpa [optionVec,← Pi.single_smul'] using H
      have H:=T.sum_mem (t:=Finset.univ) (fun j _=>h' j)
      let g : (Fin d→K)→ₗ[K] (V1×V2)×(Fin d→K) := LinearMap.inr K _ _
      change (∑j:Fin d,g (Pi.single j (x j)))∈T at H
      rw [← map_sum,LinearMap.sum_single_apply] at H
      exact H
  have h:=Submodule.finrank_mono hle
  rw [finrank_prod_sub,finrank_prod_sub,finrank_top,Module.finrank_fin_fun] at h
  exact h

theorem union_independent_large (u1:E→V1) (u2:E→V2) (R:ℕ)
    (hR:R≤Fintype.card E)
    (h : ∀ S:Finset E,R≤Fintype.card E-S.card+vrank (K:=K) u1 (S:Set E)+vrank (K:=K) u2 (S:Set E)) :
    ∃ X:Finset E,R≤X.card ∧ unionIndependent (K:=K) u1 u2 (X:Set E) := by
  classical
  let d:=Fintype.card E-R
  have hHall : Rado.Hall (K:=K) (optionVec (K:=K) u1 u2 d) (options d) := by
    intro S
    by_cases hS:S.Nonempty
    · have H:=optionSpan_lower (K:=K) u1 u2 d S hS
      have hN:=Finset.card_le_univ S
      have hR:=h S
      omega
    · have hs:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
      simp [hs]
  obtain ⟨f,hf,hi⟩:= Rado.vector_rado (K:=K) (optionVec (K:=K) u1 u2 d) (options d) hHall
  have hfi:Function.Injective f := fun a b hab=>hi.injective (congrArg (optionVec (K:=K) u1 u2 d) hab)
  let X:Finset E:=Finset.univ.filter (fun e=>∃ b:Bool,f e=Sum.inl (e,b))
  have hD:∀ e:E,e∉X→∃j:Fin d,f e=Sum.inr j := by
    intro e he
    have H:=hf e
    simp only [options,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_map,
      Finset.mem_univ,true_and,Function.Embedding.coeFn_mk] at H
    rcases H with (h0|h1)|h2
    · exact (he (by simp [X,h0])).elim
    · exact (he (by simp [X,h1])).elim
    · obtain ⟨j,hj⟩:=h2;exact ⟨j,hj.symm⟩
  let D:=fun e:{e:E//e∉X}=>Classical.choose (hD e.val e.property)
  have hd:Function.Injective D := by
    intro a b hab
    apply Subtype.ext
    apply hfi
    rw [Classical.choose_spec (hD a.val a.property),Classical.choose_spec (hD b.val b.property)]
    exact congrArg Sum.inr hab
  have hdcard:= Fintype.card_le_of_injective D hd
  rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe] at hdcard
  have hlarge:R≤X.card:=by dsimp [d] at hdcard;omega
  refine ⟨X,hlarge,?_⟩
  have hX:∀e:↥(X:Set E),∃ b:Bool,f e.val=Sum.inl (e.val,b):=by
    intro e
    have he:e.val∈X:=e.property
    simpa [X] using he
  let a:↥(X:Set E)→Bool:=fun e=>Classical.choose (hX e)
  refine ⟨a,?_⟩
  let p : V1×V2→ₗ[K] (V1×V2)×(Fin d→K) := LinearMap.inl K _ _
  have hli:=hi.comp (fun e:↥(X:Set E)=>e.val) Subtype.val_injective
  have hfun:(optionVec (K:=K) u1 u2 d ∘ f) ∘ (fun e:↥(X:Set E)=>e.val)=
      p ∘ (fun e:↥(X:Set E)=>pure u1 u2 e.val (a e)) := by
    funext e
    change optionVec (K:=K) u1 u2 d (f e.val) = p (pure u1 u2 e.val (a e))
    rw [Classical.choose_spec (hX e)]
    rfl
  rw [hfun] at hli
  exact hli.of_comp
#print axioms union_independent_large
end
end RecskiRank
