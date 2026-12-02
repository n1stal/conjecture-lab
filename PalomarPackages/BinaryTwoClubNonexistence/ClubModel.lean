module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace BinaryTwoClub
open Module Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [hField:Field K] [hFinite:Fintype K] [hChar:CharP K 2] [hAlg:Algebra (ZMod 2) K]

def IsTwoClub (n:ℕ)(U:Submodule (ZMod 2) (K×K)) : Prop :=
  finrank (ZMod 2) U=n ∧
    ∃ P:Submodule K (K×K), finrank K P=1 ∧
      finrank (ZMod 2) ↥(U⊓P.restrictScalars (ZMod 2))=2 ∧
      ∀ Q:Submodule K (K×K), finrank K Q=1 → Q≠P →
        finrank (ZMod 2) ↥(U⊓Q.restrictScalars (ZMod 2))≤1

def lineGenerator : Option K→K×K
 | none => (0,1)
 | some a => (1,a)

def projectiveLine (t:Option K) : Submodule K (K×K) := Submodule.span K {lineGenerator t}

def lineTag (p:K×K) : Option K := if p.1=0 then none else some (p.2/p.1)

theorem lineGenerator_ne_zero (t:Option K) : lineGenerator t ≠ 0 := by
  cases t <;> simp [lineGenerator,Prod.ext_iff]

theorem projectiveLine_finrank (t:Option K) : finrank K (projectiveLine t)=1 :=
  finrank_span_singleton (lineGenerator_ne_zero t)

theorem mem_line (p:K×K) (t:Option K) :
    p∈projectiveLine t ↔ ∃ a:K, a • lineGenerator t=p := Submodule.mem_span_singleton

theorem mem_vertical (p:K×K) :
    p∈projectiveLine (none:Option K) ↔ p.1=0 := by
  rw [mem_line]
  constructor
  · rintro ⟨a,ha⟩
    have h := congrArg Prod.fst ha
    simpa [lineGenerator,smul_eq_mul] using h.symm
  · intro h
    refine ⟨p.2,?_⟩
    ext <;> simp [lineGenerator,smul_eq_mul,h]

theorem mem_slope (p:K×K) (a:K) :
    p∈projectiveLine (some a) ↔ p.2=a*p.1 := by
  rw [mem_line]
  constructor
  · rintro ⟨r,hr⟩
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.snd hr
    simp [lineGenerator,smul_eq_mul] at h1 h2
    rw [←h1,←h2,mul_comm]
  · intro h
    refine ⟨p.1,?_⟩
    ext <;> simp [lineGenerator,smul_eq_mul,h,mul_comm]

theorem mem_tag (p:K×K) : p∈projectiveLine (lineTag p) := by
  unfold lineTag
  split
  · rwa [mem_vertical]
  · rw [mem_slope]
    exact (div_mul_cancel₀ _ (by assumption)).symm

theorem projectiveLine_injective : Function.Injective (projectiveLine (K:=K)) := by
  intro a b h
  have hm : lineGenerator a∈projectiveLine b := h ▸ Submodule.subset_span (Set.mem_singleton _)
  cases a <;> cases b
  · rfl
  · rw [mem_slope] at hm
    simp [lineGenerator] at hm
  · rw [mem_vertical] at hm
    simp [lineGenerator] at hm
  · rw [mem_slope] at hm
    simp [lineGenerator] at hm
    simp [hm]

theorem line_tag_unique (p:K×K)(hp:p≠0)(t:Option K)(ht:p∈projectiveLine t) :
    lineTag p=t := by
  cases t with
  | none => simp [lineTag,(mem_vertical p).mp ht]
  | some a =>
    have he := (mem_slope p a).mp ht
    have h1:p.1≠0 := by
      intro h
      apply hp
      ext <;> simp [h,he]
    simp [lineTag,h1,he,mul_div_cancel_right₀ _ h1]

theorem projectiveLine_surj (P:Submodule K (K×K))(hP:finrank K P=1) :
    ∃ t,projectiveLine t=P := by
  have hp : 0<finrank K P := by omega
  obtain ⟨p,hp⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  let x : K×K := p.val
  have hx:x≠0 := by
    intro hz; exact hp (Subtype.ext hz)
  let L:=Submodule.span K {x}
  have hl : finrank K L=1 := finrank_span_singleton hx
  have hlP:L≤P := Submodule.span_le.mpr (by simp [x])
  have hlT:L≤projectiveLine (lineTag x) := Submodule.span_le.mpr (by simp [mem_tag x])
  have h1:L=P := Submodule.eq_of_le_of_finrank_eq hlP (hl.trans hP.symm)
  have h2:L=projectiveLine (lineTag x) :=
    Submodule.eq_of_le_of_finrank_eq hlT (hl.trans (projectiveLine_finrank _).symm)
  exact ⟨lineTag x,h2.symm.trans h1⟩

end
end BinaryTwoClub
