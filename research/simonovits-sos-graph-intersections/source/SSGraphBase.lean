module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Canonically sorted endpoint pairs represent exactly simple undirected
edges, not paths or abstract intersection-size surrogates. Every row is an
actual finite edge set on the fixed n labeled vertices. -/
abbrev Vtx (n : ℕ) := Fin n
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Graph (n : ℕ) := Finset (Edge n)

def edge {n : ℕ} (a b : Vtx n) : Edge n := (min a b,max a b)

def Valid {n : ℕ} (G : Graph n) : Prop := ∀ e∈G,e.1<e.2

def adj {n : ℕ} (G : Graph n) (a b : Vtx n) : Prop := a≠b ∧ edge a b∈G

instance {n : ℕ} (G : Graph n) (a b : Vtx n) : Decidable (adj G a b) :=
  inferInstanceAs (Decidable (a≠b ∧ edge a b∈G))

lemma edge_comm {n : ℕ} (a b : Vtx n) : edge a b=edge b a := by
  simp [edge,min_comm,max_comm]

lemma edge_of_le {n : ℕ} {a b : Vtx n} (h:a≤b) : edge a b=(a,b) := by
  simp [edge,min_eq_left h,max_eq_right h]

lemma edge_eq_iff {n : ℕ} {a b c d : Vtx n} :
    edge a b=edge c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro h
    rcases le_total a b with hab|hba <;> rcases le_total c d with hcd|hdc
    · rw [edge_of_le hab,edge_of_le hcd] at h
      exact Or.inl (Prod.mk.inj h)
    · rw [edge_comm c d,edge_of_le hab,edge_of_le hdc] at h
      exact Or.inr (Prod.mk.inj h)
    · rw [edge_comm a b,edge_of_le hba,edge_of_le hcd] at h
      obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
      exact Or.inr ⟨h₂,h₁⟩
    · rw [edge_comm a b,edge_comm c d,edge_of_le hba,edge_of_le hdc] at h
      obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
      exact Or.inl ⟨h₂,h₁⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact edge_comm _ _

lemma adj_symm {n : ℕ} {G : Graph n} {a b : Vtx n} (h:adj G a b) : adj G b a :=
  ⟨h.1.symm,by rw [edge_comm];exact h.2⟩

lemma adj_irrefl {n : ℕ} (G : Graph n) (a : Vtx n) : ¬adj G a a :=
  fun h=>h.1 rfl

lemma valid_inter {n : ℕ} {G H : Graph n} (hG:Valid G) : Valid (G∩H) :=
  fun e he=>hG e (mem_inter.mp he).1

lemma adj_inter {n : ℕ} {G H : Graph n} {a b : Vtx n} :
    adj (G∩H) a b ↔ adj G a b ∧ adj H a b := by
  simp only [adj,mem_inter]
  tauto

lemma adj_mono {n : ℕ} {G H : Graph n} (h:G⊆H) {a b : Vtx n}
    (ha:adj G a b) : adj H a b := ⟨ha.1,h ha.2⟩

lemma graph_mem_adj {n : ℕ} {G : Graph n} (hG:Valid G) {e : Edge n}
    (he:e∈G) : adj G e.1 e.2 :=
  ⟨(hG e he).ne,by rw [edge_of_le (hG e he).le];exact he⟩

lemma graph_eq_of_adj {n : ℕ} {G H : Graph n} (hG:Valid G) (hH:Valid H)
    (h:∀ a b,adj G a b↔adj H a b) : G=H := by
  ext e
  constructor
  · intro he
    have ha:= (h e.1 e.2).mp (graph_mem_adj hG he)
    have hmem:=ha.2
    rwa [edge_of_le (hG e he).le] at hmem
  · intro he
    have ha:= (h e.1 e.2).mpr (graph_mem_adj hH he)
    have hmem:=ha.2
    rwa [edge_of_le (hH e he).le] at hmem

def neighbors {n : ℕ} (G : Graph n) (v : Vtx n) : Finset (Vtx n) :=
  univ.filter fun w=>adj G v w

def deg {n : ℕ} (G : Graph n) (v : Vtx n) : ℕ := (neighbors G v).card

@[simp] lemma mem_neighbors {n : ℕ} {G : Graph n} {v w : Vtx n} :
    w∈neighbors G v ↔ adj G v w := by simp [neighbors]

lemma neighbors_inter {n : ℕ} {G H : Graph n} {v : Vtx n} :
    neighbors (G∩H) v=neighbors G v∩neighbors H v := by
  ext w
  simp [adj_inter]

lemma neighbors_mono {n : ℕ} {G H : Graph n} (h:G⊆H) (v:Vtx n) :
    neighbors G v⊆neighbors H v := by
  intro w hw
  exact mem_neighbors.mpr (adj_mono h (mem_neighbors.mp hw))

/-- Literal complete adjacency equivalence under an injective placement of
the prescribed graph's vertices. All other host vertices are isolated.
Together with Valid, this specifies the whole edge set exactly. -/
def Embedded {n : ℕ} {α : Type} (H : Graph n) (f : α ↪ Vtx n)
    (R : α→α→Prop) : Prop :=
  ∀ u v,adj H u v ↔ ∃ a b,f a=u ∧ f b=v ∧ R a b

lemma embedded_adj {n : ℕ} {α : Type} {H : Graph n} {f : α↪Vtx n}
    {R : α→α→Prop} (h:Embedded H f R) (a b:α) :
    adj H (f a) (f b) ↔ R a b := by
  constructor
  · intro ha
    obtain ⟨c,d,hc,hd,hR⟩:=(h _ _).mp ha
    have hc' := f.injective hc
    have hd' := f.injective hd
    simpa [hc',hd'] using hR
  · intro ha
    exact (h _ _).mpr ⟨a,b,rfl,rfl,ha⟩

lemma embedded_neighbors {n : ℕ} {α : Type} [Fintype α] {H : Graph n}
    {f : α↪Vtx n} {R : α→α→Prop} [DecidableRel R]
    (h:Embedded H f R) (a:α) :
    neighbors H (f a)=(univ.filter (R a)).image f := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨c,d,hc,hd,hR⟩:=(h _ _).mp (mem_neighbors.mp hv)
    have ha:=f.injective hc
    subst c
    exact mem_image.mpr ⟨d,by simp [hR],hd⟩
  · intro hv
    obtain ⟨d,hd,he⟩:=mem_image.mp hv
    exact mem_neighbors.mpr ((h _ _).mpr ⟨a,d,rfl,he,(mem_filter.mp hd).2⟩)

lemma embedded_degree {n : ℕ} {α : Type} [Fintype α] {H : Graph n}
    {f : α↪Vtx n} {R : α→α→Prop} [DecidableRel R]
    (h:Embedded H f R) (a:α) :
    deg H (f a)=(univ.filter (R a)).card := by
  unfold deg
  rw [embedded_neighbors h,Finset.card_image_of_injective _ f.injective]

lemma embedded_deg_bound {n D : ℕ} {α : Type} [Fintype α] {H : Graph n}
    {f : α↪Vtx n} {R : α→α→Prop} [DecidableRel R] (h:Embedded H f R)
    (hb:∀ a,(univ.filter (R a)).card≤D) (v:Vtx n) : deg H v≤D := by
  classical
  by_cases hv:∃ a,f a=v
  · obtain ⟨a,rfl⟩:=hv
    rw [embedded_degree h]
    exact hb a
  · have h0 : neighbors H v=∅ := by
      ext w
      constructor
      · intro hw
        obtain ⟨a,b,ha,hb,_⟩:=(h _ _).mp (mem_neighbors.mp hw)
        exact (hv ⟨a,ha⟩).elim
      · simp
    simp [deg,h0]

/-- Complete pair intersections; no containment relaxation. -/
def FamilyOK {n : ℕ} (P : Graph n→Prop) (F : Finset (Graph n)) : Prop :=
  (∀ G∈F,Valid G) ∧ ∀ G∈F,∀ H∈F,G≠H→P (G∩H)

lemma family_sub {n : ℕ} {P : Graph n→Prop} {F A : Finset (Graph n)}
    (h:FamilyOK P F) (hA:A⊆F) : FamilyOK P A :=
  ⟨fun G hG=>h.1 G (hA hG),fun G hG H hH hne=>h.2 G (hA hG) H (hA hH) hne⟩

noncomputable def highRows {n : ℕ} (F : Finset (Graph n)) (D:ℕ) : Finset (Graph n) :=
  F.filter fun G=>∃ v,D<deg G v

/-- Private (D+1)-stars bound every row whose degree exceeds the common
intersection degree cap. The coarse n^(D+2) bound suffices. -/
theorem highRows_bound {n D : ℕ} {F : Finset (Graph n)}
    (hpair:∀ G∈F,∀ H∈F,G≠H→∀v,deg (G∩H) v≤D) :
    (highRows F D).card≤n^(D+2) := by
  classical
  let B:=highRows F D
  have hw : ∀ G∈B,∃ v:Vtx n,∃ W:Finset (Vtx n),
      W⊆neighbors G v ∧ W.card=D+1 := by
    intro G hG
    obtain ⟨v,hd⟩:=(mem_filter.mp hG).2
    obtain ⟨W,hsub,hcard⟩:=Finset.exists_subset_card_eq
      (show D+1≤(neighbors G v).card from hd)
    exact ⟨v,W,hsub,hcard⟩
  choose v W hsub hcard using hw
  let f : {G // G∈B}→Vtx n × Finset (Vtx n) := fun G=>(v G.1 G.2,W G.1 G.2)
  have hmap : Set.MapsTo f (univ : Finset {G // G∈B})
      ((univ : Finset (Vtx n)).product ((univ : Finset (Vtx n)).powersetCard (D+1))) := by
    intro G _
    exact mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr
      ⟨subset_univ _,hcard G.1 G.2⟩⟩
  have hinj : Function.Injective f := by
    intro G H he
    apply Subtype.ext
    by_contra hne
    have hv := congrArg Prod.fst he
    have hW := congrArg Prod.snd he
    change v G.1 G.2=v H.1 H.2 at hv
    change W G.1 G.2=W H.1 H.2 at hW
    have hI : W G.1 G.2⊆neighbors (G.1∩H.1) (v G.1 G.2) := by
      rw [neighbors_inter]
      intro a ha
      exact mem_inter.mpr ⟨hsub G.1 G.2 ha,by
        rw [hv]
        apply hsub H.1 H.2
        rwa [←hW]⟩
    have hle:=card_le_card hI
    have hc:=hcard G.1 G.2
    have hb:=hpair G.1 (mem_filter.mp G.2).1 H.1 (mem_filter.mp H.2).1 hne (v G.1 G.2)
    change (neighbors (G.1∩H.1) (v G.1 G.2)).card≤D at hb
    omega
  have hcount:=Finset.card_le_card_of_injOn f hmap hinj.injOn
  have hB : B.card≤n*n.choose (D+1) := by simpa [card_product,card_powersetCard] using hcount
  calc
    (highRows F D).card=B.card := rfl
    _ ≤ n*n.choose (D+1) := hB
    _ ≤ n*n^(D+1) := Nat.mul_le_mul_left _ (Nat.choose_le_pow n (D+1))
    _ = n^(D+2) := by rw [pow_succ];ring

/-- Real incidence vector of an actual canonical edge set. The ambient
coordinate type includes both endpoint orders; illegal coordinates stay 0. -/
noncomputable def inc {n : ℕ} (G : Graph n) (e:Edge n) : ℝ := if e∈G then 1 else 0

lemma inc_injective {n : ℕ} : Function.Injective (@inc n) := by
  classical
  intro G H he
  ext e
  have hh:=congrFun he e
  by_cases hG:e∈G <;> by_cases hH:e∈H <;> simp [inc,hG,hH] at hh ⊢

lemma inc_dot {n : ℕ} (G H : Graph n) :
    ∑ e,inc G e*inc H e=((G∩H).card:ℝ) := by
  classical
  calc
    _ = ∑ e∈(univ:Finset (Edge n)),if e∈G∩H then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases hG:e∈G <;> by_cases hH:e∈H <;> simp [inc,hG,hH]
    _ = ((G∩H).card:ℝ) := by
      rw [←Finset.sum_filter]
      have hfilter : (univ : Finset (Edge n)).filter (fun e => e∈G∩H) = G∩H := by
        ext e; simp
      rw [hfilter]
      simp

end SSGraphIntersections
