module
public import Nonembed
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Sqrt
@[expose] public section
namespace SatSquare
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def relComp {α : Type*} (R : α→α→Prop) (a b : α) : Prop := R a b ∨ R b a

def relUCTP {α : Type*} (R : α→α→Prop) : Prop :=
  ∀ a b, R a b → a≠b →
    (¬ ∃ c, R a c ∧ a≠c ∧ R c b ∧ c≠b) →
    ∃ c, c≠a ∧ c≠b ∧
      ((relComp R a c ∧ ¬relComp R b c) ∨ (¬relComp R a c ∧ relComp R b c))

def relEmb {α : Type*} (R : α→α→Prop) : Prop :=
  ∃ f : α→Model, Function.Injective f ∧ ∀ a b, R a b ↔ mLE (f a) (f b)

def isPoset {α : Type*} (R : α→α→Prop) : Prop :=
  (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b, R a b → R b a → a=b)

theorem uctp_rel {α : Type*} (F : Fam α) :
    uctp F ↔ relUCTP (fun a b : ↥F => a.1 ⊆ b.1) := by
  constructor
  · intro h a b hab hne hcover
    have hstrict : a.1 ⊂ b.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hab,fun q => hne (Subtype.ext q)⟩
    have hc : ¬ ∃ C ∈ F, a.1 ⊂ C ∧ C ⊂ b.1 := by
      rintro ⟨C,hC,hAC,hCB⟩
      exact hcover ⟨⟨C,hC⟩,(Finset.ssubset_iff_subset_ne.mp hAC).1,
        fun q => (Finset.ssubset_iff_subset_ne.mp hAC).2 (congrArg Subtype.val q),
        (Finset.ssubset_iff_subset_ne.mp hCB).1,
        fun q => (Finset.ssubset_iff_subset_ne.mp hCB).2 (congrArg Subtype.val q)⟩
    obtain ⟨C,hC,hCA,hCB,hD⟩ := h _ a.2 _ b.2 hstrict hc
    exact ⟨⟨C,hC⟩,fun q => hCA (congrArg Subtype.val q),fun q => hCB (congrArg Subtype.val q),hD⟩
  · intro h a ha b hb hab hc
    let a' : ↥F := ⟨a,ha⟩
    let b' : ↥F := ⟨b,hb⟩
    have hcover : ¬ ∃ c : ↥F, a'.1 ⊆ c.1 ∧ a'≠c ∧ c.1⊆b'.1 ∧ c≠b' := by
      rintro ⟨c,h1,h2,h3,h4⟩
      exact hc ⟨c.1,c.2,Finset.ssubset_iff_subset_ne.mpr ⟨h1,fun q => h2 (Subtype.ext q)⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨h3,fun q => h4 (Subtype.ext q)⟩⟩
    obtain ⟨c,hca,hcb,hD⟩ := h a' b' (Finset.ssubset_iff_subset_ne.mp hab).1
      (fun q => (Finset.ssubset_iff_subset_ne.mp hab).2 (congrArg Subtype.val q)) hcover
    exact ⟨c.1,c.2,fun q => hca (Subtype.ext q),fun q => hcb (Subtype.ext q),hD⟩

theorem relUCTP_move {α β : Type*} {R : α→α→Prop} {Q : β→β→Prop}
    (e : α≃β) (he : ∀ a b, R a b ↔ Q (e a) (e b))
    (h : relUCTP R) : relUCTP Q := by
  have inv : ∀ a b : β, Q a b ↔ R (e.symm a) (e.symm b) := by
    intro a b
    simpa using (he (e.symm a) (e.symm b)).symm
  intro a b hab hne hc
  let a' := e.symm a
  let b' := e.symm b
  have hn' : a'≠b' := fun q => hne (e.symm.injective q)
  have hc' : ¬ ∃ c, R a' c ∧ a'≠c ∧ R c b' ∧ c≠b' := by
    rintro ⟨c,h1,h2,h3,h4⟩
    apply hc
    refine ⟨e c,?_,?_,?_,?_⟩
    · simpa [a'] using (he a' c).mp h1
    · intro q
      apply h2
      simpa [a'] using congrArg e.symm q
    · simpa [b'] using (he c b').mp h3
    · intro q
      apply h4
      simpa [b'] using congrArg e.symm q
  obtain ⟨c,hca,hcb,hD⟩ := h a' b' ((inv a b).mp hab) hn' hc'
  refine ⟨e c,?_,?_,?_⟩
  · intro q; apply hca; simpa [a'] using congrArg e.symm q
  · intro q; apply hcb; simpa [b'] using congrArg e.symm q
  · have h1 : relComp R a' c ↔ relComp Q a (e c) := by
      simp only [relComp]
      simpa [a'] using or_congr (he a' c) (he c a')
    have h2 : relComp R b' c ↔ relComp Q b (e c) := by
      simp only [relComp]
      simpa [b'] using or_congr (he b' c) (he c b')
    rwa [h1,h2] at hD

theorem relUCTP_equiv {α β : Type*} {R : α→α→Prop} {Q : β→β→Prop}
    (e : α≃β) (he : ∀ a b, R a b ↔ Q (e a) (e b)) :
    relUCTP R ↔ relUCTP Q := by
  refine ⟨relUCTP_move e he,?_⟩
  apply relUCTP_move e.symm
  intro a b
  simpa using (he (e.symm a) (e.symm b)).symm

theorem relEmb_equiv {α β : Type*} {R : α→α→Prop} {Q : β→β→Prop}
    (e : α≃β) (he : ∀ a b, R a b ↔ Q (e a) (e b)) :
    relEmb R ↔ relEmb Q := by
  constructor
  · rintro ⟨f,hf,hr⟩
    refine ⟨f ∘ e.symm,hf.comp e.symm.injective,?_⟩
    intro a b
    have q : Q a b ↔ R (e.symm a) (e.symm b) := by
      simpa using (he (e.symm a) (e.symm b)).symm
    exact q.trans (hr _ _)
  · rintro ⟨f,hf,hr⟩
    exact ⟨f ∘ e,hf.comp e.injective,fun a b => (he a b).trans (hr _ _)⟩

/-- A finite universe of relation matrices on at most 45 vertices. -/
abbrev Code := Σ k : Fin 46, Fin k.val → Fin k.val → Bool

def codeRel (p : Code) (a b : Fin p.1.val) : Prop := p.2 a b = true

def codeBad (p : Code) : Prop :=
  isPoset (codeRel p) ∧ relUCTP (codeRel p) ∧ ¬relEmb (codeRel p)

noncomputable def forbidden : Finset Code := by
  classical
  exact Finset.univ.filter codeBad

theorem mem_forbidden (p : Code) : p∈forbidden ↔ codeBad p := by
  classical
  simp [forbidden]
attribute [irreducible] forbidden

def containsCode {α : Type*} (p : Code) (F : Fam α) : Prop :=
  ∃ f : Fin p.1.val → Finset α, Function.Injective f ∧
    (∀ a, f a∈F) ∧ ∀ a b, codeRel p a b ↔ f a ⊆ f b

def codeFree {α : Type*} (P : Finset Code) (F : Fam α) : Prop :=
  ∀ p∈P, ¬ containsCode p F

def codeSat {α : Type*} [instDecEq : DecidableEq α] (P : Finset Code) (F : Fam α) : Prop :=
  codeFree P F ∧ ∀ X, X∉F → ¬codeFree P (insert X F)

theorem codeFree_iff {α : Type*} [DecidableEq α] (F : Fam α) :
    codeFree forbidden F ↔ free F := by
  classical
  constructor
  · intro h W hW hb
    have hc : W.card < 46 := by have hh := hb.1; omega
    let k : Fin 46 := ⟨W.card,hc⟩
    let e : Fin k.val ≃ ↥W := Fintype.equivOfCardEq (by simp [k])
    let p : Code := ⟨k,fun a b => decide ((e a).1 ⊆ (e b).1)⟩
    have hrel : ∀ a b : Fin k.val, codeRel p a b ↔ (e a).1 ⊆ (e b).1 := by
      intro a b
      simp [p,codeRel]
    have hp : p∈forbidden := by
      apply (mem_forbidden p).mpr
      refine ⟨?_,?_,?_⟩
      · refine ⟨?_,?_,?_⟩
        · intro a
          exact (hrel a a).mpr (Finset.Subset.refl _)
        · intro a b c h1 h2
          exact (hrel a c).mpr ((hrel a b).mp h1 |>.trans ((hrel b c).mp h2))
        · intro a b h1 h2
          apply e.injective
          exact Subtype.ext (Finset.Subset.antisymm ((hrel a b).mp h1) ((hrel b a).mp h2))
      · exact (relUCTP_equiv e hrel).mpr ((uctp_rel W).mp hb.2.1)
      · intro he
        exact hb.2.2 ((relEmb_equiv e hrel).mp he)
    apply h p hp
    refine ⟨fun a => (e a).1,?_,fun a => hW (e a).2,hrel⟩
    intro a b q
    exact e.injective (Subtype.ext q)
  · intro h p hp he
    obtain ⟨f,hfi,hf,hrel⟩ := he
    let W := Finset.univ.image f
    have hW : W ⊆ F := by
      intro A hA
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
      exact hf a
    let fe : Fin p.1.val → ↥W := fun a => ⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
    have hfei : Function.Injective fe := fun a b q => hfi (congrArg Subtype.val q)
    have hfes : Function.Surjective fe := by
      intro A
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp A.2
      exact ⟨a,Subtype.ext ha⟩
    let e := Equiv.ofBijective fe ⟨hfei,hfes⟩
    have hcard : W.card ≤ 45 := by
      have q := Fintype.card_congr e
      simp at q
      have hv := p.1.isLt
      omega
    have hp' := (mem_forbidden p).mp hp
    have he' : ∀ a b : Fin p.1.val, codeRel p a b ↔ (e a).1 ⊆ (e b).1 := hrel
    apply h W hW
    exact ⟨hcard,(uctp_rel W).mpr ((relUCTP_equiv e he').mp hp'.2.1),
      fun q => hp'.2.2 ((relEmb_equiv e he').mpr q)⟩

theorem codeSat_iff {α : Type*} [DecidableEq α] (F : Fam α) :
    codeSat forbidden F ↔ saturated F := by
  unfold codeSat saturated
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(codeFree_iff F).mp h1,fun X hx h => h2 X hx ((codeFree_iff _).mpr h)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(codeFree_iff F).mpr h1,fun X hx h => h2 X hx ((codeFree_iff _).mp h)⟩

def famMap {α β : Type*} (e : α≃β) (F : Fam α) : Fam β :=
  F.map e.finsetCongr.toEmbedding

theorem mem_famMap {α β : Type*} (e : α≃β) {F : Fam α} {A : Finset α} :
    e.finsetCongr A ∈ famMap e F ↔ A∈F := by
  change e.finsetCongr A ∈ F.map e.finsetCongr.toEmbedding ↔ A∈F
  constructor
  · intro h
    obtain ⟨B,hB,hBA⟩ := Finset.mem_map.mp h
    have eq : B=A := e.finsetCongr.injective hBA
    simpa [eq] using hB
  · intro h
    exact Finset.mem_map.mpr ⟨A,h,rfl⟩

theorem setMap_subset {α β : Type*} (e : α≃β) (A B : Finset α) :
    e.finsetCongr A ⊆ e.finsetCongr B ↔ A⊆B := by
  simp [Equiv.finsetCongr_apply]

theorem contains_map_iff {α β : Type*} (e : α≃β) (p : Code) (F : Fam α) :
    containsCode p (famMap e F) ↔ containsCode p F := by
  classical
  constructor
  · rintro ⟨f,hfi,hf,hr⟩
    let g := e.finsetCongr.symm ∘ f
    refine ⟨g,e.finsetCongr.symm.injective.comp hfi,?_,?_⟩
    · intro a
      apply (mem_famMap e).mp
      simpa [g] using hf a
    · intro a b
      have h := setMap_subset e (g a) (g b)
      simp [g] at h
      exact (hr a b).trans h
  · rintro ⟨f,hfi,hf,hr⟩
    exact ⟨e.finsetCongr ∘ f,e.finsetCongr.injective.comp hfi,
      fun a => (mem_famMap e).mpr (hf a),
      fun a b => (hr a b).trans (setMap_subset e (f a) (f b)).symm⟩

theorem codeFree_map_iff {α β : Type*} (e : α≃β) (P : Finset Code) (F : Fam α) :
    codeFree P (famMap e F) ↔ codeFree P F := by
  unfold codeFree
  constructor <;> intro h p hp he
  · exact h p hp ((contains_map_iff e p F).mpr he)
  · exact h p hp ((contains_map_iff e p F).mp he)

theorem codeSat_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α≃β) (P : Finset Code) (F : Fam α) (h : codeSat P F) :
    codeSat P (famMap e F) := by
  constructor
  · exact (codeFree_map_iff e P F).mpr h.1
  · intro X hx hfree
    let Y := e.finsetCongr.symm X
    have hy : Y∉F := by
      intro hm
      apply hx
      simpa [Y] using (mem_famMap e).mpr hm
    apply h.2 Y hy
    apply (codeFree_map_iff e _ _).mp
    simpa [famMap,Y,Finset.map_insert] using hfree

theorem grid_saturated {s r : ℕ} (hs : 3≤s) :
    saturated (fam s r) := by
  constructor
  · exact free_of_embeds (fam_embeds hs)
  · intro X hx hfree
    obtain ⟨sel⟩ := selection_exists hs X
    let W := insert X (subFam sel.S)
    have hW : W ⊆ insert X (fam s r) := by
      intro A ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (subFam_subset sel.hvalid h)
    have hcard : W.card ≤ 45 := by
      have h1 := Finset.card_insert_le (a:=X) (s:=subFam sel.S)
      have h2 := subFam_card_le (s:=s) (r:=r) sel.S
      have h3 := sel.hcard
      change (insert X (subFam sel.S)).card ≤ 45
      omega
    exact hfree W hW ⟨hcard,sel_uctp hs sel hx,sel_nonembed hs sel hx⟩

theorem lower_bound (n : ℕ) (F : Fam (Fin n)) (h : codeSat forbidden F) :
    n ≤ F.card^2 := by
  simpa using card_lower F ((codeSat_iff F).mp h)

theorem upper_bound (n : ℕ) (hn : 9≤n) :
    ∃ F : Fam (Fin n), codeSat forbidden F ∧ F.card≤8*Nat.sqrt n+2 := by
  classical
  let s := Nat.sqrt n
  let r := n-s*s
  have hs : 3≤s := Nat.le_sqrt.mpr (by omega)
  have hsq : s*s≤n := Nat.sqrt_le n
  have hr : r≤2*s := by
    have h := Nat.sqrt_le_add n
    change n≤s*s+s+s at h
    dsimp [r]; omega
  have hsum : s*s+r=n := by dsimp [r]; omega
  let e : Ground s r ≃ Fin n := Fintype.equivOfCardEq (by simp [Ground,hsum])
  let F := famMap e (fam s r)
  refine ⟨F,codeSat_map e forbidden _ ((codeSat_iff _).mpr (grid_saturated hs)),?_⟩
  have h := fam_card_le s r
  have hcard : F.card=(fam s r).card := by simp [F,famMap]
  rw [hcard]
  change (fam s r).card≤8*s+2
  omega

/-- The square-root lower-bound order is attained by a fixed finite forbidden family. -/
theorem square_result :
    ∃ P : Finset Code,
      (∀ p∈P, isPoset (codeRel p)) ∧
      (∀ (n : ℕ) (F : Fam (Fin n)), codeSat P F → n≤F.card^2) ∧
      (∀ n : ℕ, 9≤n → ∃ F : Fam (Fin n), codeSat P F ∧ F.card≤8*Nat.sqrt n+2) :=
  ⟨forbidden,fun p hp => ((mem_forbidden p).mp hp).1,lower_bound,upper_bound⟩

end SatSquare

#print axioms SatSquare.square_result
