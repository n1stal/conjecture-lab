module
public import ESWeakExtend
public import ESWeakDual
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical
open Module

universe u
local notation "𝔽" => ZMod 2

lemma representable_subdemands {α:Type u} {r:ℕ} {B C:Finset (Finset α)}
    (hsub:∀ E∈B,∃ D∈C,E⊆D) (hR:Representable r C) : Representable r B := by
  obtain ⟨M,hM⟩:=hR
  refine ⟨M,?_⟩
  intro E hE
  obtain ⟨D,hD,hED⟩:=hsub E hE
  let f:E→D:=fun a=>⟨a.val,hED a.property⟩
  have hf:Function.Injective f := by
    intro a b he
    exact Subtype.ext (congrArg (fun z:D=>z.val) he)
  exact (hM D hD).comp f hf

lemma uniformize_demands {α:Type u} [Fintype α] [DecidableEq α] (r:ℕ)
    (B:Finset (Finset α)) (hr:r≤Fintype.card α) (hsize:∀ E∈B,E.card≤r) :
    ∃ C:Finset (Finset α),Uniform r C ∧ C.card≤B.card ∧ ∀ E∈B,∃ D∈C,E⊆D := by
  classical
  have hfill (E:B) : ∃ D:Finset α,E.val⊆D∧D.card=r := by
    obtain ⟨D,hED,hDU,hD⟩:=Finset.exists_subsuperset_card_eq
      (subset_univ E.val) (hsize E.val E.property) (by simpa using hr : r≤(univ:Finset α).card)
    exact ⟨D,hED,hD⟩
  let fill (E:B) := Classical.choose (hfill E)
  have hf (E:B) : E.val⊆fill E∧(fill E).card=r := Classical.choose_spec (hfill E)
  let C:=B.attach.image fill
  refine ⟨C,?_,(Finset.card_image_le.trans (by simp)),?_⟩
  · intro D hD
    obtain ⟨E,hE,rfl⟩:=mem_image.mp hD
    exact (hf E).2
  · intro E hE
    exact ⟨fill ⟨E,hE⟩,mem_image_of_mem _ (mem_attach _ _),(hf ⟨E,hE⟩).1⟩

/-- Every at-most-five family of prescribed column sets of size≤r
admits a binary representation, in every finite ground and rank. -/
private theorem representable_small_aux (n:ℕ) :
    ∀ (α:Type u) [Fintype α] [DecidableEq α], Fintype.card α=n →
      ∀ (r:ℕ) (B:Finset (Finset α)),r≤n→B.card≤5→(∀ E∈B,E.card≤r)→Representable r B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hα hdec hn r B hr hb hsize
    classical
    by_cases hr0:r=0
    · refine ⟨fun _=>0,?_⟩
      intro E hE
      have he : E.card=0 := by have hh:=hsize E hE;omega
      haveI : IsEmpty E := ⟨fun a=>by
        have hp:=card_pos.mpr ⟨a.val,a.property⟩
        omega⟩
      exact linearIndependent_empty_type
    by_cases hre:r=n
    · let e:α≃Fin r := Fintype.equivFinOfCardEq (hn.trans hre.symm)
      refine ⟨fun a=>Pi.single (e a) (1:𝔽),?_⟩
      intro E hE
      exact (Pi.linearIndependent_single_one (Fin r) 𝔽).comp
        (fun a:E=>e a.val) (by intro a b he;exact Subtype.ext (e.injective he))
    have hlt:r<n := by omega
    obtain ⟨C,hU,hC,hsub⟩:=uniformize_demands r B (by rw [hn];exact hr) hsize
    apply representable_subdemands hsub
    have hc:C.card≤5:=hC.trans hb
    by_cases hne:C.Nonempty
    · have low (k:ℕ) (D:Finset (Finset α)) (hk:k<n) (hD:D.card≤5)
          (hUniform:Uniform k D) (v:α) (hdeg:(D.filter fun E=>v∈E).card≤2) :
          Representable k D := by
        apply representable_extend_low hUniform v hdeg
        have hcard : Fintype.card {a:α // a≠v}=n-1 := by
          rw [Fintype.card_subtype_compl (fun a:α=>a=v),Fintype.card_subtype_eq,hn]
        apply ih (n-1) (by omega) {a:α // a≠v} hcard k
        · omega
        · exact (deleteVertex_card v D).trans hD
        · exact deleteVertex_size (fun E hE=>(hUniform E hE).le)
      by_cases hgood:∃v:α,(C.filter fun E=>v∈E).card≤2
      · obtain ⟨v,hv⟩:=hgood
        exact low r C hlt hc hU v hv
      · have hall (v:α) : 3≤(C.filter fun E=>v∈E).card := by
          by_contra hn
          exact hgood ⟨v,by omega⟩
        let D:=C.image (fun E=>univ\E)
        let k:=n-r
        have hk:k<n := by dsimp [k];omega
        have hD:D.card≤5 := Finset.card_image_le.trans hc
        have hDU:Uniform k D := by
          intro E hE
          obtain ⟨J,hJ,rfl⟩:=mem_image.mp hE
          rw [card_sdiff_of_subset (subset_univ J),card_univ,hn,hU J hJ]
        have hDdeg (v:α) : (D.filter fun E=>v∈E).card≤2 := by
          have hsub : (D.filter fun E=>v∈E)⊆(C.filter fun E=>v∉E).image (fun E=>univ\E) := by
            intro E hE
            obtain ⟨J,hJ,rfl⟩:=mem_image.mp (mem_filter.mp hE).1
            have hv:v∉J := (mem_sdiff.mp (mem_filter.mp hE).2).2
            exact mem_image.mpr ⟨J,mem_filter.mpr ⟨hJ,hv⟩,rfl⟩
          have hcard: (C.filter fun E=>v∈E).card+(C.filter fun E=>v∉E).card=C.card :=
            Finset.card_filter_add_card_filter_not (fun E=>v∈E)
          have hh:=hall v
          have h := (card_le_card hsub).trans Finset.card_image_le
          omega
        have hαne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
        have hDR:=low k D hk hD hDU (Classical.choice hαne) (hDdeg (Classical.choice hαne))
        apply representable_dual (by rw [hn];exact hr) hne hU
        simpa only [hn] using hDR
    · refine ⟨fun _=>0,?_⟩
      intro E hE
      exact (hne ⟨E,hE⟩).elim

theorem representable_at_most_five {α:Type u} [Fintype α] [DecidableEq α]
    (r:ℕ) (B:Finset (Finset α)) (hr:r≤Fintype.card α) (hB:B.card≤5)
    (hsize:∀ E∈B,E.card≤r) : Representable r B :=
  representable_small_aux (Fintype.card α) α rfl r B hr hB hsize

end ErdosSos1986
#print axioms ErdosSos1986.representable_at_most_five
