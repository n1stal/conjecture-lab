import HereditarySmall
import HereditaryOrder
import Mathlib.Data.List.Nodup

/-! Literal actual ordered-colex conclusion for hereditary edge stability.
Source-only until the guarded compiler lane is authorized. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem orderCode_prefix_absent (r l : List α) (A : Finset α)
    (h : ∀ x∈r,x∉A) : orderCode (r++l) A=orderCode l A := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    have hx : x∉A := h x (List.mem_cons_self)
    have hr : ∀ y∈r,y∉A := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [orderCode,hx,ih hr]

theorem extend_order_local {J K : Finset α} (hK : K⊆J)
    (l : List α) (hn : l.Nodup) (hl : l.toFinset=K) {a b:ℕ} (hab:a≤b) :
    ∃ l' : List α, l'.Nodup ∧ l'.toFinset=J ∧
      orderedColex l a⊆orderedColex l' b := by
  classical
  let r := (J\K).toList
  let l' := r++l
  have hr : r.Nodup := Finset.nodup_toList _
  have hd : List.Disjoint r l := by
    intro x hx hxl
    have hxJ : x∈J\K := by simpa [r] using hx
    have hxK : x∈K := by rw [←hl]; exact List.mem_toFinset.mpr hxl
    exact (Finset.mem_sdiff.mp hxJ).2 hxK
  have hn' : l'.Nodup := List.nodup_append'.mpr ⟨hr,hn,hd⟩
  have hlist : l'.toFinset=J := by
    change (r++l).toFinset=J
    rw [List.toFinset_append,hl]
    change (J\K).toList.toFinset∪K=J
    rw [Finset.toList_toFinset]
    ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_sdiff.mp h).1
      · exact hK h
    · intro h
      by_cases hk : x∈K
      · exact Finset.mem_union_right _ hk
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hk⟩)
  have hcolex : orderedColex l a⊆orderedColex l' b := by
    intro A hA
    obtain ⟨hAs,hAc⟩ := mem_ordered.mp hA
    have hAK : A⊆K := by rwa [hl] at hAs
    have hrA : ∀ x∈r,x∉A := by
      intro x hx h
      have hx' : x∈J\K := by simpa [r] using hx
      exact (Finset.mem_sdiff.mp hx').2 (hAK h)
    refine mem_ordered.mpr ⟨?_,?_⟩
    · rw [hlist]
      exact hAK.trans hK
    · change orderCode (r++l) A<b
      rw [orderCode_prefix_absent r l A hrA]
      exact hAc.trans_le hab
  exact ⟨l',hn',hlist,hcolex⟩

private theorem dual_missing_local {S : Finset α} {D G : Family α}
    (_hD : support D S) (hG : support G S) :
    (dual S D\dual S G).card=(G\D).card := by
  have he : dual S D\dual S G=(G\D).image (fun A=>S\A) := by
    ext A
    constructor
    · intro h
      obtain ⟨hAs,hmiss⟩ := mem_dual.mp (Finset.mem_sdiff.mp h).1
      have hB : S\A∈G := by
        by_contra hn
        exact (Finset.mem_sdiff.mp h).2 (mem_dual.mpr ⟨hAs,hn⟩)
      exact Finset.mem_image.mpr ⟨S\A,Finset.mem_sdiff.mpr ⟨hB,hmiss⟩,reflect_twice hAs⟩
    · intro h
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hBG,hBD⟩ := Finset.mem_sdiff.mp hB
      have hBs := hG B hBG
      exact Finset.mem_sdiff.mpr
        ⟨mem_dual.mpr ⟨Finset.sdiff_subset,by rw [reflect_twice hBs]; exact hBD⟩,
          fun h => (mem_dual.mp h).2 (by rw [reflect_twice hBs]; exact hBG)⟩
  rw [he]
  apply Finset.card_image_of_injOn
  intro A hA B hB h
  have hAs := hG A (Finset.mem_sdiff.mp hA).1
  have hBs := hG B (Finset.mem_sdiff.mp hB).1
  simpa only [reflect_twice hAs,reflect_twice hBs] using congrArg (fun T:Finset α=>S\T) h

private theorem scale_payment {e e' h : ℕ} (hp : 4*e'+h≤4*e) :
    scale*e'+h≤scale*e := by
  have he : e'≤e := by omega
  have hh : h≤4*(e-e') := by omega
  have hscale : 4≤scale := by have := scale_ge; omega
  have hm := Nat.mul_le_mul_right (e-e') hscale
  calc
    scale*e'+h≤scale*e'+4*(e-e') := Nat.add_le_add_left hh _
    _≤scale*e'+scale*(e-e') := Nat.add_le_add_left hm _
    _=scale*e := by rw [←Nat.mul_add,show e'+(e-e')=e by omega]

/-- All cardinalities, all ambient dimensions, actual ordered colex.
The constant is 2*scale for the symmetric difference, since we state
the sharper one-sided cardinal difference. -/
theorem hereditary_edge_stability (J : Finset α) (D : Family α)
    (hD : IsLower D) (hJ : support D J) :
    ∃ l : List α, l.Nodup ∧ l.toFinset=J ∧
      (D\orderedColex l D.card).card≤scale*deficit D := by
  classical
  have aux : ∀ n : ℕ, ∀ J : Finset α, J.card=n → ∀ D : Family α,
      IsLower D → support D J →
      ∃ l : List α, l.Nodup ∧ l.toFinset=J ∧
        (D\orderedColex l D.card).card≤scale*deficit D := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hn
      have halfCase : ∀ F : Family α, IsLower F → support F J →
          2*F.card≤2^n →
          ∃ l : List α, l.Nodup ∧ l.toFinset=J ∧
            (F\orderedColex l F.card).card≤scale*deficit F := by
        intro F hF hFJ hh
        by_cases htriv : F.card≤scale*deficit F
        · exact ⟨J.toList,Finset.nodup_toList _,Finset.toList_toFinset _,
            (Finset.card_le_card Finset.sdiff_subset).trans htriv⟩
        have hp : 0<F.card := by omega
        obtain ⟨K,hK,hpay⟩ := paid_restriction J F hF hFJ hp
          (by simpa [hn] using hh) (by omega)
        let F0 := restricted F K
        have hcard : K.card<n := by rw [←hn]; exact Finset.card_lt_card hK
        obtain ⟨l0,hl0,hlK,hclose⟩ := ih K.card hcard K rfl F0
          (restricted_lower hF K) (restricted_support F K)
        have hk : K⊆J := (Finset.ssubset_iff_subset_ne.mp hK).1
        have hfsub : F0⊆F := restricted_sub F K
        have hfc : F0.card≤F.card := Finset.card_le_card hfsub
        obtain ⟨l,hl,hlJ,hcomp⟩ := extend_order_local hk l0 hl0 hlK hfc
        have hdiff : (F0\orderedColex l F.card).card≤
            (F0\orderedColex l0 F0.card).card := by
          apply Finset.card_le_card
          intro A ha
          obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp ha
          exact Finset.mem_sdiff.mpr ⟨hm,fun h=>hn (hcomp h)⟩
        have htri := missing_triangle F F0 (orderedColex l F.card)
        have hsize : (F\F0).card=F.card-F0.card := Finset.card_sdiff_of_subset hfsub
        rw [hsize] at htri
        change 4*deficit F0+(F.card-F0.card)≤4*deficit F at hpay
        have htotal := scale_payment hpay
        exact ⟨l,hl,hlJ,by omega⟩
      intro F hF hFJ
      by_cases hh : 2*F.card≤2^n
      · exact halfCase F hF hFJ hh
      let Z := dual J F
      have hc : Z.card+F.card=2^n := by simpa [Z,hn] using dual_card hFJ
      have hZh : 2*Z.card≤2^n := by omega
      obtain ⟨l,hl,hlJ,hclose⟩ := halfCase Z (dual_lower hF) (dual_support J F) hZh
      have hlen : l.length=n := by rw [←List.toFinset_card_of_nodup hl,hlJ,hn]
      have hZsize : Z.card≤2^l.length := by rw [hlen]; omega
      have hFsize : F.card≤2^l.length := by rw [hlen]; omega
      let G := orderedColex l F.card
      let GZ := orderedColex l Z.card
      have hGc : G.card=F.card := ordered_card l _ hl hFsize
      have hGZc : GZ.card=Z.card := ordered_card l _ hl hZsize
      have hGs : support G J := by rw [←hlJ]; exact ordered_support _ _
      have hGdual : dual J G=GZ := by
        rw [←hlJ]
        change dual l.toFinset (orderedColex l F.card)=orderedColex l Z.card
        rw [dual_ordered l _ hFsize,hlen,show 2^n-F.card=Z.card by omega]
      have hds := dual_missing_local hFJ hGs
      change (dual J F\dual J G).card=(G\F).card at hds
      rw [hGdual] at hds
      change (Z\GZ).card=(G\F).card at hds
      have hsym : (G\F).card=(F\G).card := Finset.card_sdiff_comm hGc
      have hE := dual_deficit hFJ
      change deficit Z=deficit F at hE
      change (Z\GZ).card≤scale*deficit Z at hclose
      exact ⟨l,hl,hlJ,by rw [←hsym,←hds,←hE]; exact hclose⟩
  exact aux _ J rfl D hD hJ

#print axioms hereditary_edge_stability
end
end UCSizeStability.Hered

