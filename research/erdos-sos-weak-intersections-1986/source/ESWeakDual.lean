module
public import ESWeakBase
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical
open Module

universe u
local notation "𝔽" => ZMod 2

/-- Given independent column minors on the complementary uniform
edges, the kernel of the complementary matrix gives the original
binary representation. This is ordinary exact rank duality. -/
theorem representable_dual {α:Type u} [Fintype α] [DecidableEq α]
    {r:ℕ} {B:Finset (Finset α)} (hr:r≤Fintype.card α) (hB:B.Nonempty)
    (hU:Uniform r B)
    (hN:Representable (Fintype.card α-r) (B.image fun E=>univ\E)) :
    Representable r B := by
  classical
  let s:=Fintype.card α-r
  obtain ⟨N,hN⟩:=hN
  let L : (α→𝔽)→ₗ[𝔽](Fin s→𝔽) := Fintype.linearCombination 𝔽 N
  have hli (E:Finset α) (hE:E∈B) :
      LinearIndependent 𝔽 (fun a:(univ\E:Finset α)=>N a.val) :=
    hN _ (mem_image_of_mem _ hE)
  have hsCard (E:Finset α) (hE:E∈B) :
      Fintype.card (univ\E:Finset α)=s := by
    rw [Fintype.card_coe,Finset.card_sdiff_of_subset (subset_univ E),card_univ,hU E hE]
  obtain ⟨E0,hE0⟩:=hB
  have hspan : Submodule.span 𝔽 (Set.range (fun a:(univ\E0:Finset α)=>N a.val))=⊤ := by
    have hcard : Fintype.card ↥(univ\E0 : Finset α) =
        Module.finrank 𝔽 (Fin s→𝔽) := by
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
      exact hsCard E0 hE0
    exact (hli E0 hE0).span_eq_top_of_card_eq_finrank' hcard
  have hsurj:Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [←hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨Pi.single a.val 1,?_⟩
    change Fintype.linearCombination 𝔽 N (Pi.single a.val 1)=N a.val
    rw [Fintype.linearCombination_apply_single,one_smul]
  let K:=LinearMap.ker L
  have hdim:Module.finrank 𝔽 K=r := by
    have h:=L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,
      Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    change s+Module.finrank 𝔽 K=Fintype.card α at h
    dsimp [s] at h
    omega
  let b:=Module.finBasisOfFinrankEq 𝔽 K hdim
  let M (a:α) (i:Fin r) : 𝔽 := (b i).val a
  refine ⟨M,?_⟩
  intro E hE
  let R : K→ₗ[𝔽](E→𝔽) := {
    toFun := fun x a=>x.val a.val
    map_add' := fun x y=>rfl
    map_smul' := fun c x=>rfl }
  have hinj : Function.Injective R := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    funext a
    by_cases ha:a∈E
    · exact congrFun hx ⟨a,ha⟩
    · have hsum : ∑ a:α, x.val a • N a=0 := by
        have hh:=LinearMap.mem_ker.mp x.property
        simpa only [L,Fintype.linearCombination_apply] using hh
      have hzero : ∑ j∈E, x.val j • N j=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hh : x.val j=0 := congrFun hx ⟨j,hj⟩
        simp [hh]
      have hrest : ∑ j∈(univ\E), x.val j • N j=0 := by
        rw [←Finset.sum_sdiff (subset_univ E),hzero,add_zero] at hsum
        exact hsum
      have hh := (Fintype.linearIndependent_iff.mp (hli E hE))
        (fun j:(univ\E:Finset α)=>x.val j.val) (by exact (Finset.sum_coe_sort (univ\E) (fun j => x.val j • N j)).trans hrest)
      exact hh ⟨a,by simp [ha]⟩
  have hedim:Module.finrank 𝔽 K=Module.finrank 𝔽 (E→𝔽) := by
    rw [hdim,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hU E hE]
  have hsurjR:Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hedim).mp hinj
  apply Fintype.linearIndependent_iff.mpr
  intro g hg a
  let f : K→ₗ[𝔽]𝔽 :=
    ∑ j:E, g j • (LinearMap.proj j.val).comp K.subtype
  have hf (x:K) : f x = ∑ j:E,g j*x.val j.val := by
    simp [f,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul]
  have hf0 : f=0 := by
    apply b.ext
    intro i
    rw [hf]
    have hh:=congrArg (fun z : Fin r→𝔽=>z i) hg
    simpa [M,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
  obtain ⟨x,hx⟩:=hsurjR (Pi.single a 1)
  have hfX : f x=0 := by rw [hf0];rfl
  rw [hf] at hfX
  have hpoint (j:E) : x.val j.val=(Pi.single a (1:𝔽) : E→𝔽) j := by
    change R x j=(Pi.single a (1:𝔽) : E→𝔽) j
    exact congrFun hx j
  simpa [hpoint,Pi.single_apply,mul_ite,Finset.sum_ite_eq'] using hfX

end ErdosSos1986
