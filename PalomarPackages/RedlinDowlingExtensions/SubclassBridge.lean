module
public import TernaryPair
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Basic
@[expose] public section
namespace DowlingExtensions
open Finset Submodule Module
noncomputable section
abbrev DSub (n:ℕ) := Submodule (ZMod 3) (Vec n)
def IsHyper {n:ℕ} (U:DSub n) : Prop :=
  finrank (ZMod 3) U+1=n ∧ ksparse U=U
def Modular {n:ℕ} (U V:DSub n) : Prop :=
  finrank (ZMod 3) ↥(ksparse (U⊓V))+2=n
def IsSubclass {n:ℕ} (S:Set (DSub n)) : Prop :=
  (∀ U∈S,IsHyper U) ∧
  (∀ U∈S,∀ V∈S, U≠V→Modular U V→∀ W,IsHyper W→ksparse (U⊓V)≤W→W∈S)
def normalClass {n:ℕ} (S:Set (DSub n)) : Set (Vec n) :=
  {f | f≠0 ∧ (knormal f).ker∈S}
theorem ker_isHyper {n:ℕ} {f:Vec n} (hf:f≠0) :
    IsHyper (knormal f).ker :=
  ⟨knormal_ker_finrank hf,knormal_ker_spanned hf⟩
theorem hyper_exists_normal {n:ℕ} {U:DSub n} (hU:IsHyper U) :
    ∃ f:Vec n,f≠0 ∧ (knormal f).ker=U := by
  have h : finrank (ZMod 3) (Vec n ⧸ U)+finrank (ZMod 3) U=n := by
    simpa [Module.finrank_pi_fintype] using U.finrank_quotient_add_finrank
  have hr : finrank (ZMod 3) (Vec n ⧸ U)=finrank (ZMod 3) (ZMod 3) := by
    rw [Module.finrank_self]
    have := hU.1
    omega
  let e : (Vec n ⧸ U) ≃ₗ[ZMod 3] ZMod 3 := LinearEquiv.ofFinrankEq _ _ hr
  let F := e.toLinearMap.comp U.mkQ
  let f : Vec n := fun i=>F (Pi.single i 1)
  have he : knormal f=F := by
    apply LinearMap.ext
    intro x
    calc
      knormal f x = ∑ i,x i • F (Pi.single i 1) := by
        change (∑ i, f i*x i)=_
        apply sum_congr rfl; intro i _; simp [f, mul_comm]
      _=F (∑ i,x i • Pi.single i 1) := by rw [map_sum]; simp [map_smul]
      _=F x := by rw [coordinate_expand]
  have hker : F.ker=U := by
    ext x
    change e (U.mkQ x)=0↔x∈U
    rw [←e.map_zero, e.injective.eq_iff]
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  have hf : f≠0 := by
    intro zero
    rw [zero] at he
    have hz : knormal (0:Vec n)=0 := by ext x; simp [knormal]
    rw [hz] at he
    have htop : U=⊤ := by rw [←hker,←he,LinearMap.ker_zero]
    have ht := hU.1
    rw [htop,finrank_top,Module.finrank_pi_fintype] at ht
    simp at ht
  exact ⟨f,hf,he ▸ hker⟩
theorem normalClass_injective {n:ℕ} :
    Function.Injective (fun S:{S:Set (DSub n)//IsSubclass S}=>normalClass S.val) := by
  intro S T h
  change normalClass S.val=normalClass T.val at h
  apply Subtype.ext
  ext U
  constructor
  · intro hu
    obtain ⟨f,hf,hker⟩:=hyper_exists_normal (S.property.1 _ hu)
    have hb : f∈normalClass S.val:=⟨hf,hker.symm▸hu⟩
    rw [h] at hb
    exact hker ▸ hb.2
  · intro hu
    obtain ⟨f,hf,hker⟩:=hyper_exists_normal (T.property.1 _ hu)
    have hb : f∈normalClass T.val:=⟨hf,hker.symm▸hu⟩
    rw [←h] at hb
    exact hker ▸ hb.2
end
end DowlingExtensions
