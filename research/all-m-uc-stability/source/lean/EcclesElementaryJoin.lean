import EcclesRootPartition
import EcclesJoinArithmetic
import Mathlib.Combinatorics.SetFamily.HarrisKleitman

/-! Source-only join of the elementary origin-cube container with actual
simply rooted compression and the standard Harris--Kleitman inequality.
No external arbitrary-m stability theorem is required. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The exact intermediate supplied by the elementary entropy+colex
container proof, through two operations: minimize cost and bound colex
entropy slack by 5/12 times size. -/
def ContainerBound (α : Type*) [DecidableEq α] [Fintype α] : Prop :=
  ∀ D : Family α,D.Nonempty→IsLower D→∀ Δ : ℝ,
    (colexWeight D.card:ℝ)-weight D≤Δ→
    ∃ J : Finset α,
      ((D\J.powerset).card:ℝ)≤(5/12:ℝ)*D.card+2*Δ ∧
      (J.powerset.card:ℝ)≤D.card+4*((5/12:ℝ)*D.card+2*Δ)

theorem origin_restricted_harris {C E : Family α} (hC : IsLower C) (hE : IsLower E)
    (J : Finset α) : (((C∩J.powerset).card:ℝ)*((E∩J.powerset).card:ℝ))≤
      ((J.powerset.card:ℝ))*((C∩E).card:ℝ) := by
  have h1 : IsLowerSet (↑(C∩J.powerset) : Set (Finset α)) := by
    intro A X hAX hX
    have hx := Finset.mem_inter.mp hX
    exact Finset.mem_inter.mpr ⟨hC A hx.1 X hAX,Finset.mem_powerset.mpr (hAX.trans (Finset.mem_powerset.mp hx.2))⟩
  have h2 : IsLowerSet (↑(E∩J.powerset) : Set (Finset α)) := by
    intro A X hAX hX
    have hx := Finset.mem_inter.mp hX
    exact Finset.mem_inter.mpr ⟨hE A hx.1 X hAX,Finset.mem_powerset.mpr (hAX.trans (Finset.mem_powerset.mp hx.2))⟩
  have hh := h1.le_card_inter_finset' h2
    (fun _ h=>Finset.mem_powerset.mp (Finset.mem_inter.mp h).2)
    (fun _ h=>Finset.mem_powerset.mp (Finset.mem_inter.mp h).2)
  have hs : ((C∩J.powerset)∩(E∩J.powerset))⊆C∩E := by
    intro A hA
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hA
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1,(Finset.mem_inter.mp h2).1⟩
  have hc := Nat.mul_le_mul_left (2^J.card) (Finset.card_le_card hs)
  have hn := hh.trans hc
  rw [←Finset.card_powerset] at hn
  simpa only [Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr hn

private theorem restricted_bound {C D Q : Family α} (hc : C⊆D) :
    (C.card:ℝ)≤((C∩Q).card:ℝ)+((D\Q).card:ℝ) := by
  have hs : C\Q⊆D\Q := by
    intro A hA
    exact Finset.mem_sdiff.mpr ⟨hc (Finset.mem_sdiff.mp hA).1,(Finset.mem_sdiff.mp hA).2⟩
  have hh := Finset.card_sdiff_add_card_inter C Q
  have hle := Finset.card_le_card hs
  simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr (show C.card≤(C∩Q).card+(D\Q).card by omega)

/-- The elementary stability theorem with explicit absolute constants.
The `EdgeBound` and `ContainerBound` are mathematical premises only until
independent combinatorial proof modules instantiate them. -/
theorem elementary_gap (hEdge : EdgeBound α) (hContainer : ContainerBound α)
    (B : Family α) (hB : B.Nonempty) (hr : SimplyRooted B)
    (hR : ∀ i : α,((rootFamily B i).card:ℝ)≤(1/16:ℝ)*B.card) :
    (1/10000:ℝ)*B.card≤delta B := by
  classical
  by_contra! hsmall
  let m : ℝ := B.card
  let Δ : ℝ := delta B
  have hm : 0<m := by dsimp [m];exact Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hΔ : 0≤Δ := le_trans (Nat.cast_nonneg _) (full_shadow_deficit B hr hEdge)
  change Δ<(1/10000:ℝ)*m at hsmall
  obtain ⟨S⟩ := actual_root_split B (1/16:ℝ) JoinArithmetic.rootcap_nonneg hr hR
  let l := (univ : Finset α).toList
  have hall : ∀ i : α,i∈l := by intro i;simp [l]
  let D := downImage B l
  let C := downImage S.C l
  let E := downImage S.E l
  have hDl : IsLower D := final_downset B l hall
  have hCl : IsLower C := final_downset S.C l hall
  have hEl : IsLower E := final_downset S.E l hall
  have hCd : C⊆D := downImage_monotone S.subC l
  have hEd : E⊆D := downImage_monotone S.subE l
  have hDcard : D.card=B.card := downImage_card B l
  have hDn : D.Nonempty := by
    apply Finset.card_pos.mp
    rw [hDcard]
    exact Finset.card_pos.mpr hB
  have hCcard : S.a≤C.card := by simpa [C,downImage_card] using S.a_le
  have hEcard : S.b≤E.card := by simpa [E,downImage_card] using S.b_le
  have hcardD : (D.card:ℝ)=m := congrArg (fun n:ℕ=>(n:ℝ)) hDcard
  have hweight : (colexWeight D.card:ℝ)-weight D≤Δ := by
    have hh := compression_weight_identity hr l
    have hhr : (weight B:ℝ)+(fixedRows B l).card=(weight D:ℝ)+B.card := by
      simpa only [Nat.cast_add] using congrArg (fun n:ℕ=>(n:ℝ)) hh
    rw [hDcard]
    dsimp [Δ,delta]
    exact JoinArithmetic.weight_gap (Nat.cast_nonneg _) hhr
  obtain ⟨J,hJ⟩ := hContainer D hDn hDl Δ hweight
  let Q := J.powerset
  let r : ℝ := (D\Q).card
  let q : ℝ := Q.card
  have hrq : r≤(417/1000:ℝ)*m := by
    have hh := hJ.1
    change r≤(5/12:ℝ)*D.card+2*Δ at hh
    rw [hcardD] at hh
    exact JoinArithmetic.boundR hm.le hsmall hh
  have hq : q≤3*m := by
    have hh := hJ.2
    change q≤D.card+4*((5/12:ℝ)*D.card+2*Δ) at hh
    rw [hcardD] at hh
    exact JoinArithmetic.boundQ hm.le hsmall hh
  have hu0 : (S.empty:ℝ)≤(fullShadowRows B).card := (Nat.cast_le (α:=ℝ)).mpr S.empty_le
  have hu : (S.empty:ℝ)≤Δ := hu0.trans (full_shadow_deficit B hr hEdge)
  have ha : (468/1000:ℝ)*m≤(S.a:ℝ) := by
    have h₁ := S.sum
    have h₂ := S.diff₂
    change (S.a:ℝ)+(S.b:ℝ)+(S.empty:ℝ)=m at h₁
    change (S.b:ℝ)-(S.a:ℝ)≤(1/16:ℝ)*m at h₂
    exact JoinArithmetic.branchLower hm.le hsmall hu h₁ h₂
  have hb : (468/1000:ℝ)*m≤(S.b:ℝ) := by
    have h₁ := S.sum
    have h₂ := S.diff₁
    change (S.a:ℝ)+(S.b:ℝ)+(S.empty:ℝ)=m at h₁
    change (S.a:ℝ)-(S.b:ℝ)≤(1/16:ℝ)*m at h₂
    exact JoinArithmetic.branchLower hm.le hsmall hu (by simpa only [add_comm] using h₁) h₂
  let x : ℝ := (C∩Q).card
  let y : ℝ := (E∩Q).card
  let o : ℝ := (C∩E).card
  have hx : m/20≤x := by
    have hh : (C.card:ℝ)≤x+r := restricted_bound (Q:=Q) hCd
    have hc : (S.a:ℝ)≤C.card := (Nat.cast_le (α:=ℝ)).mpr hCcard
    exact JoinArithmetic.restrictedLower hm.le ha hrq (hc.trans hh)
  have hy : m/20≤y := by
    have hh : (E.card:ℝ)≤y+r := restricted_bound (Q:=Q) hEd
    have hc : (S.b:ℝ)≤E.card := (Nat.cast_le (α:=ℝ)).mpr hEcard
    exact JoinArithmetic.restrictedLower hm.le hb hrq (hc.trans hh)
  have ho : 0≤o := Nat.cast_nonneg _
  have hxy : x*y≤q*o := origin_restricted_harris hCl hEl J
  have hov : o≤4*Δ := compressed_overlap hr S.rootedC S.rootedE S.subC S.subE S.commonShadow hEdge l hall
  exact JoinArithmetic.impossible hm hsmall hx hy ho hq hov hxy

/-- Literal stability statement, on every finite actual ground. -/
theorem eccles_dimension_free_given_bounds (hEdge : EdgeBound α) (hContainer : ContainerBound α)
    (B : Family α) (hB : B.Nonempty) (hr : SimplyRooted B)
    (hR : ∀ i : α,((rootFamily B i).card:ℝ)≤(1/16:ℝ)*B.card) :
    (weight B:ℝ)≤(colexWeight B.card:ℝ)+(1-1/10000:ℝ)*B.card := by
  have hh := elementary_gap hEdge hContainer B hB hr hR
  dsimp [delta] at hh
  exact JoinArithmetic.finalWeight hh

#print axioms elementary_gap
#print axioms eccles_dimension_free_given_bounds
end
end EcclesDimensionFree
