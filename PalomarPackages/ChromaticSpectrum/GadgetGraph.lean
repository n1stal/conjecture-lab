module
public import PairCount
@[expose] public section
namespace ChromaticSpectrum

abbrev Vertex (k t w : ℕ) := Fin k ⊕ ((Fin t × Bool) ⊕ Fin w)
abbrev Neighborhoods (k t : ℕ) := Fin t → Bool → Finset (Fin k)

def gadgetAdj {k t w : ℕ} (N : Neighborhoods k t) : Vertex k t w → Vertex k t w → Prop
  | Sum.inl a, Sum.inl b => a≠b
  | Sum.inl a, Sum.inr (Sum.inl p) => a∈N p.1 p.2
  | Sum.inr (Sum.inl p), Sum.inl a => a∈N p.1 p.2
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => p.1=q.1 ∧ p.2≠q.2
  | _,_ => False

def gadgetGraph {k t : ℕ} (w : ℕ) (N : Neighborhoods k t) : SimpleGraph (Vertex k t w) where
  Adj := gadgetAdj N
  symm := ⟨by
    intro u v h
    rcases u with a|u
    · rcases v with b|v
      · exact Ne.symm h
      · rcases v with p|i <;> exact h
    · rcases u with p|i
      · rcases v with a|v
        · exact h
        · rcases v with q|j
          · exact ⟨h.1.symm,h.2.symm⟩
          · exact h
      · rcases v with a|v
        · exact h
        · rcases v with q|j <;> exact h⟩
  loopless := ⟨by
    intro u h
    cases u with
    | inl a => exact h rfl
    | inr v =>
      cases v with
      | inl p => exact h.2 rfl
      | inr z => exact h⟩

def coreColor {k t w q : ℕ} {N : Neighborhoods k t} (c : ProperColor (gadgetGraph w N) q) :
    Fin k ↪ Fin q :=
  ⟨fun a=>c.val (Sum.inl a),fun a b h=>by
    by_contra hne
    exact c.property (Sum.inl a) (Sum.inl b) hne h⟩

def pairColor {k t w q : ℕ} {N : Neighborhoods k t} (c : ProperColor (gadgetGraph w N) q)
    (j : Fin t) : PairChoice (coreColor c) (N j false) (N j true) :=
  ⟨(c.val (Sum.inr (Sum.inl (j,false))),c.val (Sum.inr (Sum.inl (j,true)))),by
    constructor
    · intro h
      obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp h
      exact c.property (Sum.inl a) (Sum.inr (Sum.inl (j,false))) ha hea
    constructor
    · intro h
      obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp h
      exact c.property (Sum.inl a) (Sum.inr (Sum.inl (j,true))) ha hea
    · exact c.property _ _ ⟨rfl,Bool.false_ne_true⟩⟩

def extendColor {k t w q : ℕ} {N : Neighborhoods k t}
    (c : Fin k ↪ Fin q) (p : ∀j:Fin t, PairChoice c (N j false) (N j true)) (z : Fin w→Fin q) :
    Vertex k t w → Fin q :=
  Sum.elim c (Sum.elim (fun jb => if jb.2 then (p jb.1).val.2 else (p jb.1).val.1) z)

theorem extend_proper {k t w q : ℕ} {N : Neighborhoods k t}
    (c : Fin k ↪ Fin q) (p : ∀j:Fin t, PairChoice c (N j false) (N j true)) (z : Fin w→Fin q) :
    ∀ u v, (gadgetGraph w N).Adj u v → extendColor c p z u ≠ extendColor c p z v := by
  intro u v h
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      exact fun he => h (c.injective he)
    | inr v =>
      cases v with
      | inr i => exact False.elim h
      | inl v =>
        obtain ⟨j,b⟩ := v
        cases b with
        | false =>
          intro he
          exact (p j).property.1 (Finset.mem_image.mpr ⟨a,h,he⟩)
        | true =>
          intro he
          exact (p j).property.2.1 (Finset.mem_image.mpr ⟨a,h,he⟩)
  | inr u =>
    cases u with
    | inr i =>
      cases v <;> exact False.elim h
    | inl u =>
      cases v with
      | inl a =>
        obtain ⟨j,b⟩ := u
        cases b with
        | false =>
          intro he
          exact (p j).property.1 (Finset.mem_image.mpr ⟨a,h,he.symm⟩)
        | true =>
          intro he
          exact (p j).property.2.1 (Finset.mem_image.mpr ⟨a,h,he.symm⟩)
      | inr v =>
        cases v with
        | inr i => exact False.elim h
        | inl v =>
          obtain ⟨i,a⟩ := u
          obtain ⟨j,b⟩ := v
          change i=j ∧ a≠b at h
          obtain ⟨rfl,hab⟩ := h
          cases a <;> cases b
          · exact False.elim (hab rfl)
          · exact (p i).property.2.2
          · exact (p i).property.2.2.symm
          · exact False.elim (hab rfl)

def gadgetColorEquiv (k t w q : ℕ) (N : Neighborhoods k t) :
    ProperColor (gadgetGraph w N) q ≃
      (Σ c : Fin k ↪ Fin q, (∀j:Fin t, PairChoice c (N j false) (N j true)) × (Fin w→Fin q)) where
  toFun c := ⟨coreColor c,fun j=>pairColor c j,fun i=>c.val (Sum.inr (Sum.inr i))⟩
  invFun p := ⟨extendColor p.1 p.2.1 p.2.2,extend_proper p.1 p.2.1 p.2.2⟩
  left_inv c := by
    apply Subtype.ext
    funext u
    cases u with
    | inl a => rfl
    | inr v =>
      cases v with
      | inr i => rfl
      | inl p => obtain ⟨j,b⟩:=p; cases b <;> rfl
  right_inv p := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Prod.ext
      · funext j
        apply Subtype.ext
        rfl
      · rfl

end ChromaticSpectrum
