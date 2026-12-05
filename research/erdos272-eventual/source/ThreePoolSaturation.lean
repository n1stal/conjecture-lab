/- Independent finite saturation lemma for the alternate structural proof.
   No external proof dependencies. -/
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Choose

@[expose] public section
namespace Erdos272Eventual
open Finset

variable {κ τ : Type*} [DecidableEq κ] [DecidableEq τ]

def poolGood (C : Finset κ) (W : κ → Finset τ) (P : Finset τ) : Finset κ :=
  C.filter (fun x => (W x ∩ P).card = 1)

def poolMiss (C : Finset κ) (W : κ → Finset τ) (P : Finset τ) : Finset κ :=
  C.filter (fun x => (W x ∩ P).card = 0)

theorem pool_good_budget (C : Finset κ) (W : κ → Finset τ) (P : Finset τ)
    (hW : (C : Set κ).PairwiseDisjoint W) :
    2*C.card ≤ P.card+(poolGood C W P).card+2*(poolMiss C W P).card := by
  classical
  have hd : (C : Set κ).PairwiseDisjoint (fun x => W x ∩ P) := by
    intro x hx y hy hxy
    exact (hW hx hy hxy).mono (Finset.inter_subset_left) (Finset.inter_subset_left)
  have hsum : (∑ x∈C,(W x∩P).card) ≤ P.card := by
    rw [←Finset.card_biUnion hd]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_inter.mp hz).2
  have hpoint (x : κ) (hx : x∈C) :
      2 ≤ (W x∩P).card+(if (W x∩P).card=1 then 1 else 0)+
        2*(if (W x∩P).card=0 then 1 else 0) := by
    split_ifs <;> omega
  have h := Finset.sum_le_sum hpoint
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_boole] at h
  change C.card*2 ≤ (∑ x∈C,(W x∩P).card)+(poolGood C W P).card+2*(poolMiss C W P).card at h
  omega

/-- Finite three-pool saturation. A token meeting both outer pools but not
the middle pool must use a distinct second middle-only token except for
the explicitly bounded missing/duplicate supply. -/
theorem three_pool_saturation (C : Finset κ) (W : κ → Finset τ)
    (P₁ P₂ P₃ : Finset τ) (hW : (C : Set κ).PairwiseDisjoint W)
    (E₁ E₂ E₃ : ℕ)
    (hE₁ : (poolMiss C W P₁).card≤E₁)
    (hE₂ : (poolMiss C W P₂).card≤E₂)
    (hE₃ : (poolMiss C W P₃).card≤E₃) :
    ((P₁∩P₃)\P₂).card+4*C.card ≤
      (P₂\(P₁∪P₃)).card+2*P₁.card+P₂.card+P₃.card+
        2*(E₁+E₂+E₃) := by
  classical
  let Gⱼ (P : Finset τ) := poolGood C W P
  let G := (Gⱼ P₁∩Gⱼ P₂)∩Gⱼ P₃
  have hGC (x : κ) (hx : x∈G) : x∈C :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).1
  have hG₁ (x : κ) (hx : x∈G) : (W x∩P₁).card=1 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).2
  have hG₂ (x : κ) (hx : x∈G) : (W x∩P₂).card=1 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2).2
  have hG₃ (x : κ) (hx : x∈G) : (W x∩P₃).card=1 :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have hGsmall : (Gⱼ P₁).card+(Gⱼ P₂).card+(Gⱼ P₃).card ≤
      G.card+2*C.card := by
    have h12 := Finset.card_union_add_card_inter (Gⱼ P₁) (Gⱼ P₂)
    have h12sub : Gⱼ P₁∪Gⱼ P₂⊆C :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h123 := Finset.card_union_add_card_inter (Gⱼ P₁∩Gⱼ P₂) (Gⱼ P₃)
    have h123sub : (Gⱼ P₁∩Gⱼ P₂)∪Gⱼ P₃⊆C :=
      Finset.union_subset (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have h₁ := Finset.card_le_card h12sub
    have h₂ := Finset.card_le_card h123sub
    dsimp [G]
    omega
  have h1 := pool_good_budget C W P₁ hW
  have h2 := pool_good_budget C W P₂ hW
  have h3 := pool_good_budget C W P₃ hW
  have hGbudget : 4*C.card≤G.card+P₁.card+P₂.card+P₃.card+2*(E₁+E₂+E₃) := by
    dsimp [Gⱼ] at hGsmall
    omega
  let U := G.biUnion (fun x => W x∩P₁)
  have hUP : U⊆P₁ := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_inter.mp hz).2
  have hUcard : U.card=G.card := by
    have hd : (G : Set κ).PairwiseDisjoint (fun x=> W x∩P₁) := by
      intro x hx y hy hxy
      exact (hW (hGC x hx) (hGC y hy) hxy).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ x∈G,1 := Finset.sum_congr rfl hG₁
      _ = _ := by simp
  let L := (P₁∩P₃)\P₂
  let R := P₂\(P₁∪P₃)
  have hLsub : L⊆P₁ := by
    intro z hz
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1
  have hLU : (L∩U).card≤R.card := by
    have hex (z : τ) (hz : z∈L∩U) :
        ∃ x∈G,z∈W x := by
      obtain ⟨x,hx,hzU⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).2
      exact ⟨x,hx,(Finset.mem_inter.mp hzU).1⟩
    choose g hg hgw using hex
    have he₂ (z : τ) (hz : z∈L∩U) : ∃ v,v∈W (g z hz)∩P₂ := by
      exact Finset.card_pos.mp (by rw [hG₂ _ (hg z hz)];decide)
    choose f hf using he₂
    let map (z : ↥(L∩U)) := f z z.property
    have hm : ∀ z : ↥(L∩U),map z∈R := by
      intro z
      have hz := Finset.mem_sdiff.mp (Finset.mem_inter.mp z.property).1
      have hzp := Finset.mem_inter.mp hz.1
      have hfz := Finset.mem_inter.mp (hf z z.property)
      refine Finset.mem_sdiff.mpr ⟨hfz.2,?_⟩
      intro h
      have he : (z:τ)=map z := by
        rcases Finset.mem_union.mp h with hp | hp
        · obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (hG₁ _ (hg z z.property))
          have hza : (z:τ)∈W (g z z.property)∩P₁ :=
            Finset.mem_inter.mpr ⟨hgw z z.property,hzp.1⟩
          have hfa : map z∈W (g z z.property)∩P₁ :=
            Finset.mem_inter.mpr ⟨hfz.1,hp⟩
          rw [ht] at hza hfa
          exact (Finset.mem_singleton.mp hza).trans (Finset.mem_singleton.mp hfa).symm
        · obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (hG₃ _ (hg z z.property))
          have hza : (z:τ)∈W (g z z.property)∩P₃ :=
            Finset.mem_inter.mpr ⟨hgw z z.property,hzp.2⟩
          have hfa : map z∈W (g z z.property)∩P₃ :=
            Finset.mem_inter.mpr ⟨hfz.1,hp⟩
          rw [ht] at hza hfa
          exact (Finset.mem_singleton.mp hza).trans (Finset.mem_singleton.mp hfa).symm
      exact hz.2 (he.symm ▸ hfz.2)
    have hi : Function.Injective map := by
      intro z w he
      have hgz := hGC _ (hg z z.property)
      have hgw' := hGC _ (hg w w.property)
      have hfz := (Finset.mem_inter.mp (hf z z.property)).1
      have hfw := (Finset.mem_inter.mp (hf w w.property)).1
      have heg : g z z.property=g w w.property := by
        by_contra h
        change map w ∈ W (g w w.property) at hfw
        rw [← he] at hfw
        exact (Finset.disjoint_left.mp (hW hgz hgw' h)) hfz hfw
      have hz1 : (z:τ)∈W (g z z.property)∩P₁ := Finset.mem_inter.mpr
        ⟨hgw z z.property,(Finset.mem_inter.mp
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp z.property).1).1).1⟩
      have hw1 : (w:τ)∈W (g z z.property)∩P₁ := by
        rw [heg]
        exact Finset.mem_inter.mpr ⟨hgw w w.property,(Finset.mem_inter.mp
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp w.property).1).1).1⟩
      obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (hG₁ _ (hg z z.property))
      rw [ht] at hz1 hw1
      exact Subtype.ext ((Finset.mem_singleton.mp hz1).trans (Finset.mem_singleton.mp hw1).symm)
    have hcard := Fintype.card_le_of_injective
      (fun z : ↥(L∩U) => (⟨map z,hm z⟩ : ↥R))
      (fun x y h => hi (congrArg Subtype.val h))
    simpa using hcard
  have hUnion := Finset.card_le_card (Finset.union_subset hLsub hUP)
  have hCards := Finset.card_union_add_card_inter L U
  dsimp [L,R] at hLU hUnion hCards
  omega

end Erdos272Eventual
