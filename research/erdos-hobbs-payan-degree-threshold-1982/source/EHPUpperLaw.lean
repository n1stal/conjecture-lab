module
public import EHPTriangleCount
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ErdosHobbsPayan1982
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Finset
open scoped BigOperators Classical
universe u
variable {α:Type u} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Uniform finite indexed sampling, allowing repetitions, of actual maximal
cliques. This is closed under three independent sample draws. -/
structure CliqueLaw (G:SimpleGraph α) where
  Index : Type u
  finite : Fintype Index
  inhab : Nonempty Index
  row : Index→Finset α
  valid : ∀i,MaxClique G (row i)

variable {G:SimpleGraph α}

noncomputable def sampleSize (L:CliqueLaw G) : ℕ := @Fintype.card L.Index L.finite

noncomputable def containing (L:CliqueLaw G)(v:α) : Finset L.Index := by
  letI := L.finite
  exact univ.filter (fun i=>v∈L.row i)

lemma mem_containing (L:CliqueLaw G) (v:α)(i:L.Index) :
    i∈containing L v ↔ v∈L.row i := by
  classical
  simp [containing]

noncomputable def maxInc (L:CliqueLaw G) : ℕ :=
  (univ:Finset α).sup (fun v=>(containing L v).card)

lemma containing_le_max (L:CliqueLaw G)(v:α) : (containing L v).card≤maxInc L :=
  Finset.le_sup (f:=fun v=>(containing L v).card) (mem_univ v)

lemma sampleSize_pos (L:CliqueLaw G) : 0<sampleSize L := by
  letI := L.finite
  letI := L.inhab
  exact Fintype.card_pos

lemma sampleSize_le (L:CliqueLaw G) : sampleSize L ≤ Fintype.card α*maxInc L := by
  classical
  letI := L.finite
  have hsub : (univ : Finset L.Index)⊆(univ:Finset α).biUnion (containing L) := by
    intro i hi
    obtain ⟨v,hv⟩ := maxClique_nonempty (L.valid i)
    exact mem_biUnion.mpr ⟨v,mem_univ _,(mem_containing L v i).mpr hv⟩
  calc
    sampleSize L = (univ:Finset L.Index).card := by simp [sampleSize]
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑v:α,(containing L v).card := card_biUnion_le
    _ ≤ ∑_v:α,maxInc L := sum_le_sum fun v _=>containing_le_max L v
    _ = _ := by simp

noncomputable def initialLaw (G:SimpleGraph α) : CliqueLaw G where
  Index:=α
  finite:=inferInstance
  inhab:=inferInstance
  row v:=Classical.choose (exists_maxClique G (clique_singleton G v))
  valid v:=(Classical.choose_spec (exists_maxClique G (clique_singleton G v))).1

lemma initialLaw_self (v:α) : v∈(initialLaw G).row v :=
  (Classical.choose_spec (exists_maxClique G (clique_singleton G v))).2 (mem_singleton_self _)

lemma initialLaw_bound (D:ℕ)(hd:∀v,(closedNbr G v).card≤D) :
    maxInc (initialLaw G)≤D := by
  apply Finset.sup_le
  intro v hv
  have hsub : (containing (initialLaw G) v : Finset α)⊆(closedNbr G v : Finset α) := by
    intro i hi
    exact clique_closed_mem ((initialLaw G).valid i).1
      ((mem_containing (initialLaw G) v i).mp hi) (initialLaw_self (G:=G) i)
  exact (card_le_card hsub).trans (hd v)

noncomputable def pairWitness (L:CliqueLaw G)(h:IntersectingMaxCliques G)
    (i j:L.Index) : α := Classical.choose (h _ _ (L.valid i) (L.valid j))

lemma witness_mem (L:CliqueLaw G)(h:IntersectingMaxCliques G)(i j:L.Index) :
    pairWitness L h i j∈L.row i ∧ pairWitness L h i j∈L.row j :=
  mem_inter.mp (Classical.choose_spec (h _ _ (L.valid i) (L.valid j)))

noncomputable def triSeed (L:CliqueLaw G)(h:IntersectingMaxCliques G)(i j k:L.Index) :
    Finset α := {pairWitness L h i j,pairWitness L h j k,pairWitness L h k i}

lemma triSeed_clique (L:CliqueLaw G)(h:IntersectingMaxCliques G)(i j k:L.Index) :
    Clique G (triSeed L h i j k) := by
  classical
  have h1 := (L.valid j).1 _ (witness_mem L h i j).2 _ (witness_mem L h j k).1
  have h2 := (L.valid k).1 _ (witness_mem L h j k).2 _ (witness_mem L h k i).1
  have h3 := (L.valid i).1 _ (witness_mem L h k i).2 _ (witness_mem L h i j).1
  intro a ha b hb
  simp only [triSeed,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact closed_refl _ _ | exact h1 | exact h2 | exact h3 |
      exact closed_symm h1 | exact closed_symm h2 | exact closed_symm h3

noncomputable def triLaw (L:CliqueLaw G)(h:IntersectingMaxCliques G) : CliqueLaw G := by
  letI := L.finite
  letI := L.inhab
  exact {
    Index:=L.Index×(L.Index×L.Index)
    finite:=inferInstance
    inhab:=inferInstance
    row:=fun p=>Classical.choose (exists_maxClique G (triSeed_clique L h p.1 p.2.1 p.2.2))
    valid:=fun p=>(Classical.choose_spec
      (exists_maxClique G (triSeed_clique L h p.1 p.2.1 p.2.2))).1 }

lemma triLaw_contains (L:CliqueLaw G)(h:IntersectingMaxCliques G)(i j k:L.Index) :
    triSeed L h i j k ⊆ (triLaw L h).row (i,j,k) :=
  (Classical.choose_spec (exists_maxClique G (triSeed_clique L h i j k))).2

lemma sampleSize_triLaw (L:CliqueLaw G)(h:IntersectingMaxCliques G) :
    sampleSize (triLaw L h)=sampleSize L^3 := by
  letI := L.finite
  letI := L.inhab
  change Fintype.card (L.Index×(L.Index×L.Index))=(Fintype.card L.Index)^3
  rw [Fintype.card_prod,Fintype.card_prod]
  ring

/-- A symmetric relation on sampled rows, used for the finite triangle gate.
It includes every pair whose selected witness is in the closed neighborhood. -/
def nearRelation (L:CliqueLaw G)(v:α)(i j:L.Index) : Prop :=
  ∃x∈closedNbr G v,x∈L.row i ∧ x∈L.row j

lemma nearRelation_symm (L:CliqueLaw G)(v:α)(i j:L.Index) :
    nearRelation L v i j ↔ nearRelation L v j i := by
  constructor <;> rintro ⟨x,hx,hi,hj⟩ <;> exact ⟨x,hx,hj,hi⟩

/-- Uniform union bound on the pair relation. -/
lemma near_pairs_bound (L:CliqueLaw G)(D:ℕ)(hd:∀v,(closedNbr G v).card≤D)(v:α) :
    letI := L.finite
    (relPairs (nearRelation L v)).card≤D*(maxInc L)^2 := by
  classical
  letI := L.finite
  let f : α→Finset (L.Index×L.Index) := fun x=>(containing L x)×ˢ(containing L x)
  have hsub : relPairs (nearRelation L v)⊆(closedNbr G v).biUnion f := by
    intro ij hij
    obtain ⟨x,hx,hi,hj⟩ := (mem_relPairs _ _ _).mp hij
    apply mem_biUnion.mpr
    exact ⟨x,hx,mem_product.mpr ⟨(mem_containing L x _).mpr hi,
      (mem_containing L x _).mpr hj⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑x∈closedNbr G v,(f x).card := card_biUnion_le
    _ ≤ ∑_x∈closedNbr G v,(maxInc L)^2 := by
      apply sum_le_sum
      intro x hx
      simpa [f,card_product,pow_two] using Nat.mul_le_mul
        (containing_le_max L x) (containing_le_max L x)
    _ = (closedNbr G v).card*(maxInc L)^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hd v)

lemma triLaw_near (L:CliqueLaw G)(h:IntersectingMaxCliques G)(v:α) :
    letI := L.finite
    containing (triLaw L h) v ⊆ relTriples (nearRelation L v) := by
  classical
  letI := L.finite
  intro p hp
  have hv := (mem_containing (triLaw L h) v p).mp hp
  have hs := triLaw_contains L h p.1 p.2.1 p.2.2
  have hc := (triLaw L h).valid p
  have h1 : pairWitness L h p.1 p.2.1∈(triLaw L h).row p :=
    hs (by simp [triSeed])
  have h2 : pairWitness L h p.2.1 p.2.2∈(triLaw L h).row p :=
    hs (by simp [triSeed])
  have h3 : pairWitness L h p.2.2 p.1∈(triLaw L h).row p :=
    hs (by simp [triSeed])
  apply (mem_relTriples _ _ _ _).mpr
  exact ⟨⟨_,clique_closed_mem hc.1 hv h1,witness_mem L h _ _⟩,
    ⟨_,clique_closed_mem hc.1 hv h2,witness_mem L h _ _⟩,
    ⟨_,clique_closed_mem hc.1 hv h3,witness_mem L h _ _⟩⟩

theorem triLaw_maxInc_sq (L:CliqueLaw G)(h:IntersectingMaxCliques G)
    (D:ℕ)(hd:∀v,(closedNbr G v).card≤D) :
    (maxInc (triLaw L h))^2≤D^3*(maxInc L)^6 := by
  classical
  letI := L.finite
  obtain ⟨v,hv,he⟩:= Finset.exists_mem_eq_sup (univ:Finset α) univ_nonempty
    (fun v=>(containing (triLaw L h) v).card)
  change maxInc (triLaw L h)=(containing (triLaw L h) v).card at he
  rw [he]
  calc
    _ ≤ (relTriples (nearRelation L v)).card^2 :=
      Nat.pow_le_pow_left (card_le_card (triLaw_near L h v)) _
    _ ≤ (relPairs (nearRelation L v)).card^3 :=
      triangle_card_sq_le _ (nearRelation_symm L v)
    _ ≤ (D*(maxInc L)^2)^3 := Nat.pow_le_pow_left (near_pairs_bound L D hd v) _
    _ = _ := by ring

noncomputable def spread (L:CliqueLaw G) : ℝ := (maxInc L:ℝ)/(sampleSize L:ℝ)

lemma spread_nonneg (L:CliqueLaw G) : 0≤spread L := by
  unfold spread
  positivity

lemma spread_lower (L:CliqueLaw G) : 1/(Fintype.card α:ℝ)≤spread L := by
  have hs : (0:ℝ)<(sampleSize L:ℝ) := by exact_mod_cast (sampleSize_pos L)
  have hn : (0:ℝ)<(Fintype.card α:ℝ) := by positivity
  have h := sampleSize_le L
  unfold spread
  apply (div_le_div_iff₀ hn hs).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast h

lemma spread_initial (D:ℕ)(hd:∀v,(closedNbr G v).card≤D) :
    spread (initialLaw G)≤(D:ℝ)/(Fintype.card α:ℝ) := by
  unfold spread
  change (maxInc (initialLaw G):ℝ)/(Fintype.card α:ℝ)≤_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast initialLaw_bound D hd

theorem spread_contract (L:CliqueLaw G)(h:IntersectingMaxCliques G)
    (D:ℕ)(hd:∀v,(closedNbr G v).card≤D) :
    (spread (triLaw L h))^2≤(D:ℝ)^3*(spread L)^6 := by
  have ham := triLaw_maxInc_sq L h D hd
  have hR : (maxInc (triLaw L h):ℝ)^2≤(D:ℝ)^3*(maxInc L:ℝ)^6 := by
    exact_mod_cast ham
  unfold spread
  rw [sampleSize_triLaw]
  push_cast
  rw [div_pow,div_pow,←pow_mul]
  norm_num
  exact (div_le_div_of_nonneg_right hR (by positivity)).trans_eq (by ring)

end ErdosHobbsPayan1982
