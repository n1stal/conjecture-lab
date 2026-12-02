module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Sym.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace RandomIndependent
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def within (A : Finset V) : Finset (Sym2 V) :=
  A.offDiag.image Sym2.mk.uncurry

theorem mem_within (A : Finset V) (x y : V) :
    s(x,y) ∈ within A ↔ x∈A ∧ y∈A ∧ x≠y := by
  simp only [within, mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩
    have hh : a∈A ∧ b∈A ∧ a≠b := by simpa using hab
    rcases Sym2.eq_iff.mp h with h'|h' <;> obtain ⟨rfl,rfl⟩ := h' <;>
      aesop
  · rintro ⟨hx,hy,hne⟩
    exact ⟨(x,y),by simpa using And.intro hx (And.intro hy hne),rfl⟩

theorem within_card (A : Finset V) : (within A).card=A.card.choose 2 :=
  Sym2.card_image_offDiag A

theorem within_mono {A B : Finset V} (h : A⊆B) : within A⊆within B := by
  intro z hz
  induction z using Sym2.ind with
  | h x y =>
    obtain ⟨hx,hy,hne⟩:x∈A ∧ y∈A ∧ x≠y := (mem_within A x y).mp hz
    exact (mem_within B x y).mpr ⟨h hx,h hy,hne⟩

theorem within_inter (A B : Finset V) : within A∩within B=within (A∩B) := by
  ext z
  induction z using Sym2.ind with
  | h x y => simp only [mem_inter,mem_within]; tauto

variable [Fintype V]

def allEdges (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  within (univ : Finset V)

abbrev Sample (V : Type*) [Fintype V] [DecidableEq V] :=
  ↥((allEdges V).powerset)

def graphOf (a : Sample V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (a.val : Set (Sym2 V))

def edgeMask (G : SimpleGraph V) : Sample V := by
  classical
  refine ⟨univ.filter (fun z=>z∈G.edgeSet), ?_⟩
  apply mem_powerset.mpr
  intro z hz
  induction z using Sym2.ind with
  | h x y =>
    have hadj : G.Adj x y := by simpa using hz
    exact (mem_within _ _ _).mpr ⟨mem_univ _,mem_univ _,G.ne_of_adj hadj⟩

theorem graphOf_edgeMask (G : SimpleGraph V) : graphOf (edgeMask G)=G := by
  classical
  unfold graphOf
  have h : ((edgeMask G).val : Set (Sym2 V))=G.edgeSet := by
    ext z; simp [edgeMask]
  rw [h,SimpleGraph.fromEdgeSet_edgeSet]

theorem edgeMask_graphOf (a : Sample V) : edgeMask (graphOf a)=a := by
  classical
  apply Subtype.ext
  ext z
  induction z using Sym2.ind with
  | h x y =>
    have hsub : a.val⊆allEdges V := mem_powerset.mp a.property
    constructor
    · intro hz
      have hh : (graphOf a).Adj x y := by simpa [edgeMask] using hz
      exact ((SimpleGraph.fromEdgeSet_adj _).mp hh).1
    · intro hz
      have hne := ((mem_within _ x y).mp (hsub hz)).2.2
      have hh : (graphOf a).Adj x y :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨hz,hne⟩
      simpa [edgeMask] using hh

def graphEquiv : Sample V ≃ SimpleGraph V :=
  ⟨graphOf,edgeMask,edgeMask_graphOf,graphOf_edgeMask⟩

def indepCount (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (G.indepSetFinset k).card

def Unimodal (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, m ≤ Fintype.card V ∧
    (∀ k<m, indepCount G k ≤ indepCount G (k+1)) ∧
    (∀ k, m≤k → k<Fintype.card V → indepCount G (k+1) ≤ indepCount G k)

def prob (Ω : Type*) [Fintype Ω] (P : Ω→Prop) : ℝ :=
  (Nat.card {x : Ω // P x}:ℝ)/Fintype.card Ω

theorem prob_equiv {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ] (e : Ω≃Ψ) (P : Ψ→Prop) :
    prob Ω (P∘e)=prob Ψ P := by
  unfold prob
  rw [Fintype.card_congr e]
  congr 1
  apply congrArg (fun x:ℕ=>(x:ℝ))
  apply Nat.card_congr
  exact
    { toFun := fun x=>⟨e x.val,x.property⟩
      invFun := fun y=>⟨e.symm y.val,by simpa using y.property⟩
      left_inv := fun x=>Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y=>Subtype.ext (e.apply_symm_apply _) }

theorem graph_count (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (SimpleGraph V)=2^(Fintype.card V).choose 2 := by
  rw [←Fintype.card_congr (graphEquiv (V:=V))]
  rw [Fintype.card_coe,card_powerset]
  simp [allEdges,within_card]

theorem indep_iff_absent (a : Sample V) (A : Finset V) :
    (graphOf a).IsIndepSet (A:Set V) ↔ Disjoint a.val (within A) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    induction z using Sym2.ind with
    | h x y =>
      obtain ⟨hx,hy,hne⟩ := (mem_within A x y).mp hzB
      exact h hx hy hne ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hzA,hne⟩)
  · intro h x hx y hy hne hadj
    exact Finset.disjoint_left.mp h (((SimpleGraph.fromEdgeSet_adj _).mp hadj).1)
      ((mem_within A x y).mpr ⟨hx,hy,hne⟩)

theorem absent_card (F : Finset (Sym2 V)) (hF:F⊆allEdges V) :
    Nat.card {a : Sample V // Disjoint a.val F}=2^((allEdges V).card-F.card) := by
  have e : {a : Sample V // Disjoint a.val F} ≃ ↥((allEdges V\F).powerset) :=
    { toFun := fun a=>⟨a.val.val,mem_powerset.mpr (subset_sdiff.mpr
        ⟨mem_powerset.mp a.val.property,a.property⟩)⟩
      invFun := fun a=>⟨⟨a.val,mem_powerset.mpr (subset_trans (mem_powerset.mp a.property)
        sdiff_subset)⟩,(subset_sdiff.mp (mem_powerset.mp a.property)).2⟩
      left_inv := fun a=>Subtype.ext (Subtype.ext rfl)
      right_inv := fun a=>Subtype.ext rfl }
  rw [Nat.card_congr e]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_powerset,card_sdiff_of_subset hF]

theorem absent_prob (F : Finset (Sym2 V)) (hF:F⊆allEdges V) :
    prob (Sample V) (fun a=>Disjoint a.val F)=1/(2:ℝ)^F.card := by
  unfold prob
  rw [absent_card F hF]
  have hc : Fintype.card (Sample V)=2^(allEdges V).card := by rw [Fintype.card_coe,card_powerset]
  rw [hc]
  push_cast
  rw [←Nat.sub_add_cancel (card_le_card hF),pow_add]
  field_simp; simp

end
end RandomIndependent
