import EcclesCubeEdges
import EcclesPolygonDiscrete
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Tauto

/-! Working source. An asymmetric origin-cube stability inequality, valid
for every nonempty downset on *any* finite ground set. -/
namespace EcclesDimensionFree.PolyContainer
open EcclesDimensionFree.Elem EcclesDimensionFree.PolyBackup
noncomputable section
open Finset
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def weakDef (m : ℕ) (w : ℝ) : ℝ := pot m-2*w

def cost (D Q : Family α) : ℝ := ((D\Q).card:ℝ)+((Q\D).card:ℝ)/4

theorem cost_nonneg (D Q : Family α) : 0≤cost D Q := by unfold cost;positivity

theorem cost_change {D E : Family α} (h : E⊆D) (Q : Family α) :
    cost E Q≤cost D Q+((D.card:ℝ)-E.card)/4 ∧
    cost D Q≤cost E Q+((D.card:ℝ)-E.card) := by
  classical
  have c := Finset.card_sdiff_add_card_eq_card h
  have h₁ := Finset.card_le_card (Finset.sdiff_subset_sdiff h (subset_refl Q))
  have h₂ := Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_refl Q) h)
  have hc₁ : Q\E⊆(Q\D)∪(D\E) := by
    intro x hx
    by_cases hxd : x∈D
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxd,(Finset.mem_sdiff.mp hx).2⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,hxd⟩))
  have hc₂ : D\Q⊆(E\Q)∪(D\E) := by
    intro x hx
    by_cases hxe : x∈E
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxe,(Finset.mem_sdiff.mp hx).2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,hxe⟩))
  have c₁ := (Finset.card_le_card hc₁).trans (Finset.card_union_le _ _)
  have c₂ := (Finset.card_le_card hc₂).trans (Finset.card_union_le _ _)
  have h₁' : ((E\Q).card:ℝ)≤(D\Q).card:=by exact_mod_cast h₁
  have h₂' : ((Q\D).card:ℝ)≤(Q\E).card:=by exact_mod_cast h₂
  have c' : ((D\E).card:ℝ)+E.card=D.card:=by exact_mod_cast c
  have c₁' : ((Q\E).card:ℝ)≤(Q\D).card+(D\E).card:=by exact_mod_cast c₁
  have c₂' : ((D\Q).card:ℝ)≤(E\Q).card+(D\E).card:=by exact_mod_cast c₂
  unfold cost;constructor <;>linarith

theorem cost_slices (D Q : Family α) (i : α) : cost D Q =
    cost (D.nonMemberSubfamily i) (Q.nonMemberSubfamily i)+
    cost (D.memberSubfamily i) (Q.memberSubfamily i) := by
  classical
  have hs₀ (A B : Family α) :
      (A\B).nonMemberSubfamily i=A.nonMemberSubfamily i\B.nonMemberSubfamily i := by
    ext x; simp only [Finset.mem_sdiff,Finset.mem_nonMemberSubfamily]; tauto
  have hs₁ (A B : Family α) :
      (A\B).memberSubfamily i=A.memberSubfamily i\B.memberSubfamily i := by
    ext x; simp only [Finset.mem_sdiff,Finset.mem_memberSubfamily]; tauto
  have hc (A B : Family α) :
      (((A.nonMemberSubfamily i\B.nonMemberSubfamily i).card):ℝ)+
      ((A.memberSubfamily i\B.memberSubfamily i).card:ℝ)=(A\B).card := by
    rw [← hs₀,← hs₁]
    exact_mod_cast slices_card (A\B) i
  unfold cost
  linarith only [hc D Q,hc Q D]

private theorem sub_without {i : α} {S X : Finset α} (h : i∉X) :
    X⊆insert i S ↔ X⊆S := by
  constructor
  · intro hs j ht
    rcases Finset.mem_insert.mp (hs ht) with hh|hh
    · exact (h (hh ▸ ht)).elim
    · exact hh
  · intro hs;exact hs.trans (Finset.subset_insert _ _)

private theorem cube_fixed (S : Finset α) {i : α} (hi : i∉S) :
    S.powerset.nonMemberSubfamily i=S.powerset ∧ S.powerset.memberSubfamily i=∅ := by
  constructor
  · ext X
    simp only [Finset.mem_nonMemberSubfamily,Finset.mem_powerset]
    exact ⟨And.left,fun h=>⟨h,fun hx=>hi (h hx)⟩⟩
  · ext X
    simp only [Finset.mem_memberSubfamily,Finset.mem_powerset,Finset.notMem_empty,iff_false]
    rintro ⟨hs,_⟩
    exact hi (hs (Finset.mem_insert_self _ _))

private theorem cube_free (S : Finset α) {i : α} (hi : i∉S) :
    (insert i S).powerset.nonMemberSubfamily i=S.powerset ∧
    (insert i S).powerset.memberSubfamily i=S.powerset := by
  constructor
  · ext X
    simp only [Finset.mem_nonMemberSubfamily,Finset.mem_powerset]
    exact ⟨fun h=>(sub_without h.2).mp h.1,fun hs=>⟨hs.trans (Finset.subset_insert _ _),fun hx=>hi (hs hx)⟩⟩
  · ext X
    simp only [Finset.mem_memberSubfamily,Finset.mem_powerset]
    exact ⟨fun h=>(sub_without h.2).mp ((Finset.subset_insert _ _).trans h.1),
      fun hs=>⟨Finset.insert_subset_insert _ hs,fun hx=>hi (hs hx)⟩⟩

private theorem fixed_cost (D : Family α) (S : Finset α) {i : α} (hi : i∉S) :
    cost D S.powerset=cost (D.nonMemberSubfamily i) S.powerset+(D.memberSubfamily i).card := by
  rw [cost_slices D _ i,(cube_fixed _ hi).1,(cube_fixed _ hi).2]
  simp [cost]

private theorem free_cost (D : Family α) (S : Finset α) {i : α} (hi : i∉S) :
    cost D (insert i S).powerset=
      cost (D.nonMemberSubfamily i) S.powerset+cost (D.memberSubfamily i) S.powerset := by
  rw [cost_slices D _ i,(cube_free _ hi).1,(cube_free _ hi).2]

theorem split_tent_weight (a b : ℕ) (hb : 0<b) (hba : b≤a) (x y : ℝ) :
    weakDef a x+weakDef b y+min (b:ℝ) ((5/8)*((a:ℝ)-b)) ≤ weakDef (a+b) (x+y+b) := by
  have H:=pot_split a b hb hba
  unfold weakDef
  linarith

theorem weak_container_on (S : Finset α) :
    ∀D : Family α,D.Nonempty → IsLower D → (∀A∈D,A⊆S) →
      ∃J⊆S, cost D J.powerset≤weakDef D.card (weight D) := by
  classical
  induction S using Finset.induction_on with
  | empty=>
    intro D hDn _ hs
    obtain ⟨A,hA⟩:=hDn
    have ha:A=∅:=Finset.subset_empty.mp (hs A hA)
    have hD:D={∅} := le_antisymm
      (fun X hX=>Finset.mem_singleton.mpr (Finset.subset_empty.mp (hs X hX)))
      (Finset.singleton_subset_iff.mpr (ha ▸ hA))
    refine ⟨∅,subset_refl _,?_⟩
    simp [hD,cost,weakDef,weight]
  | @insert i S hi ih=>
    intro D hDn hd hs
    let L:=D.nonMemberSubfamily i
    let U:=D.memberSubfamily i
    have Hlower:IsLowerSet (D : Set (Finset α)) := fun _ _ hle hm => hd _ hm _ hle
    have hsub:U⊆L:=Hlower.memberSubfamily_subset_nonMemberSubfamily
    have hlower:IsLower L:=fun A hA B hBA=>Hlower.nonMemberSubfamily hBA hA
    have hupper:IsLower U:=fun A hA B hBA=>Hlower.memberSubfamily hBA hA
    have hcard:L.card+U.card=D.card:=slices_card D i
    have hweight' : (weight D:ℝ)=(weight L:ℝ)+weight U+U.card:=by exact_mod_cast slices_weight D i
    have hln:L.Nonempty:=by
      obtain ⟨A,hA⟩:=hDn
      exact ⟨∅,Finset.mem_nonMemberSubfamily.mpr ⟨hd A hA _ (Finset.empty_subset _),by simp⟩⟩
    obtain ⟨J₀,hJ₀,e₀⟩:=ih L hln hlower (absent_support D hs)
    have hi₀ : i∉J₀:=fun h=>hi (hJ₀ h)
    by_cases hu:U.Nonempty
    · obtain ⟨J₁,hJ₁,e₁⟩:=ih U hu hupper (present_support D hs)
      have hi₁ : i∉J₁:=fun h=>hi (hJ₁ h)
      have hh:=split_tent_weight L.card U.card (Finset.card_pos.mpr hu)
        (Finset.card_le_card hsub) (weight L) (weight U)
      rw [hcard,←hweight'] at hh
      by_cases hg:(U.card:ℝ)≤5/8*((L.card:ℝ)-U.card)
      · rw [min_eq_left hg] at hh
        refine ⟨J₀,hJ₀.trans (Finset.subset_insert _ _),?_⟩
        rw [fixed_cost D _ hi₀]
        have hnn:=cost_nonneg U J₁.powerset
        linarith
      · rw [min_eq_right (le_of_not_ge hg)] at hh
        have h₀:= (cost_change hsub J₀.powerset).1
        have h₁:= (cost_change hsub J₁.powerset).2
        by_cases hm:cost L J₀.powerset+cost U J₀.powerset ≤
            cost L J₁.powerset+cost U J₁.powerset
        · refine ⟨insert i J₀,Finset.insert_subset_insert _ hJ₀,?_⟩
          rw [free_cost D _ hi₀];linarith
        · refine ⟨insert i J₁,Finset.insert_subset_insert _ hJ₁,?_⟩
          rw [free_cost D _ hi₁];linarith
    · have hU:U=∅:=Finset.not_nonempty_iff_eq_empty.mp hu
      have hcard0 : L.card=D.card:=by simpa [hU] using hcard
      have hweight0 : (weight D:ℝ)=weight L:=by simpa [hU,weight] using hweight'
      refine ⟨J₀,hJ₀.trans (Finset.subset_insert _ _),?_⟩
      rw [fixed_cost D _ hi₀]
      change cost L J₀.powerset+(U.card:ℝ)≤_
      simpa only [hU,Finset.card_empty,Nat.cast_zero,add_zero,hcard0,hweight0] using e₀

theorem weak_container [Fintype α] (D : Family α) (hn:D.Nonempty) (hl:IsLower D) :
    ∃J : Finset α,cost D J.powerset≤weakDef D.card (weight D) := by
  obtain ⟨J,_,h⟩:=weak_container_on Finset.univ D hn hl (fun X _=>Finset.subset_univ X)
  exact ⟨J,h⟩

/-- The uniform absolute-constant input to the root-partition proof.
No edge-stability axiom or unknown comparison constant is required. -/
theorem eccles_container_cost [Fintype α] (D : Family α) (hn:D.Nonempty) (hl:IsLower D) :
    ∃J : Finset α, ((D\J.powerset).card:ℝ)+((J.powerset\D).card:ℝ)/4 ≤
      (5/12)*(D.card:ℝ)+2*((colexWeight D.card:ℝ)-weight D) := by
  obtain ⟨J,hJ⟩:=weak_container D hn hl
  have hc:=pot_colex D.card
  rw [W_eq_colex] at hc
  refine ⟨J,?_⟩
  unfold cost weakDef at hJ
  linarith

theorem eccles_container [Fintype α] (D : Family α) (hn:D.Nonempty) (hl:IsLower D)
    (Δ : ℝ) (hd:(colexWeight D.card:ℝ)-weight D≤Δ) :
    ∃J : Finset α, ((D\J.powerset).card:ℝ)≤(5/12)*(D.card:ℝ)+2*Δ ∧
      (J.powerset.card:ℝ)≤D.card+4*((5/12)*(D.card:ℝ)+2*Δ) := by
  obtain ⟨J,hJ⟩:=weak_container D hn hl
  have hc:=pot_colex D.card
  rw [W_eq_colex] at hc
  have hg:cost D J.powerset≤5/12*(D.card:ℝ)+2*Δ := by
    unfold weakDef at hJ
    linarith
  have hout : ((D\J.powerset).card:ℝ)≤cost D J.powerset := by
    unfold cost
    have : 0≤((J.powerset\D).card:ℝ):=by positivity
    linarith
  have hmiss : ((J.powerset\D).card:ℝ)≤4*cost D J.powerset := by
    unfold cost
    have : 0≤((D\J.powerset).card:ℝ):=by positivity
    linarith
  have hdist:=Finset.card_sdiff_add_card_inter J.powerset D
  have hin:=Finset.card_le_card (Finset.inter_subset_right : J.powerset∩D⊆D)
  have hn' : J.powerset.card≤D.card+(J.powerset\D).card := by omega
  have hnr : (J.powerset.card:ℝ)≤D.card+((J.powerset\D).card:ℝ):=by exact_mod_cast hn'
  exact ⟨J,hout.trans hg,by linarith⟩

#print axioms weak_container
#print axioms eccles_container
end
end EcclesDimensionFree.PolyContainer
