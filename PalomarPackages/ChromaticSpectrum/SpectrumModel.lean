module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace ChromaticSpectrum
open Polynomial

def ProperColor {V : Type*} (G : SimpleGraph V) (q : ℕ) :=
  {c : V → Fin q // ∀ u v, G.Adj u v → c u ≠ c v}

noncomputable instance properColorFintype {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    Fintype (ProperColor G q) := by
  classical
  unfold ProperColor
  infer_instance

def IsChromatic {V : Type*} (G : SimpleGraph V) (P : Polynomial ℝ) : Prop :=
  ∀ q : ℕ, P.eval (q:ℝ) = (Nat.card (ProperColor G q):ℝ)

def spectrum (n d : ℕ) : Set ℝ :=
  {x | ∃ G : SimpleGraph (Fin n), ∃ P : Polynomial ℝ, IsChromatic G P ∧ P.eval (-(d:ℝ))=x}

noncomputable def spectrumCard (n d : ℕ) : ℕ := Nat.card ↥(spectrum n d)

theorem chromatic_unique {V : Type*} {G : SimpleGraph V} {P Q : Polynomial ℝ}
    (hP : IsChromatic G P) (hQ : IsChromatic G Q) : P=Q := by
  by_contra h
  have hn : P-Q≠0 := sub_ne_zero.mpr h
  let f : ℕ → ↥(P-Q).roots.toFinset := fun q => ⟨q,by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot.def,Polynomial.eval_sub,hP q,hQ q,sub_self]⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := congrArg Subtype.val hab
    change (a:ℝ)=(b:ℝ) at he
    exact_mod_cast he
  have hfin : Finite ℕ := Finite.of_injective f hf
  exact @not_finite ℕ inferInstance hfin

def colorRelabel {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) (q : ℕ) :
    ProperColor G q ≃ ProperColor (G.map e) q where
  toFun c := ⟨c.val ∘ e.symm,by
    intro u v h
    rcases h with ⟨_,a,b,hab,rfl,rfl⟩
    simpa using c.property a b hab⟩
  invFun c := ⟨c.val ∘ e,fun u v h=>c.property _ _ ⟨fun he => h.ne (e.injective he),u,v,h,rfl,rfl⟩⟩
  left_inv c := Subtype.ext (by funext u; simp)
  right_inv c := Subtype.ext (by funext u; simp)

theorem chromatic_relabel {V W : Type*} (G : SimpleGraph V) (e : V ≃ W)
    (P : Polynomial ℝ) (hP : IsChromatic G P) : IsChromatic (G.map e) P := by
  intro q
  rw [hP q,Nat.card_congr (colorRelabel G e q)]

theorem spectrum_member {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Polynomial ℝ)
    (hP : IsChromatic G P) (n d : ℕ) (hn : Fintype.card V=n) :
    P.eval (-(d:ℝ))∈spectrum n d := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  exact ⟨G.map e,P,chromatic_relabel G e P hP,rfl⟩

theorem spectrum_finite (n d : ℕ) : Finite ↥(spectrum n d) := by
  classical
  let f : ↥(spectrum n d) → SimpleGraph (Fin n) := fun x=>Classical.choose x.property
  have hf : Function.Injective f := by
    intro x y hxy
    have hx := Classical.choose_spec x.property
    have hy := Classical.choose_spec y.property
    change ∃ P,IsChromatic (f x) P ∧ P.eval (-(d:ℝ))=x.val at hx
    change ∃ P,IsChromatic (f y) P ∧ P.eval (-(d:ℝ))=y.val at hy
    rw [←hxy] at hy
    obtain ⟨P,hP,hx⟩ := hx
    obtain ⟨Q,hQ,hy⟩ := hy
    exact Subtype.ext (hx.symm.trans ((congrArg (fun P:Polynomial ℝ=>P.eval (-(d:ℝ))) (chromatic_unique hP hQ)).trans hy))
  exact Finite.of_injective f hf

end ChromaticSpectrum
