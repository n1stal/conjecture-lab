module
public import SSGraphBase
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

private lemma skew_rank_bound {ι β : Type} [Fintype ι] [Fintype β]
    (sz : ι→ℕ) (x y : ι→β→ℝ)
    (diag : ∀ i, (∑ b, x i b*y i b)≠0)
    (cross : ∀ i j, i≠j → sz j≤sz i → (∑ b, x i b*y j b)=0) :
    Fintype.card ι ≤ Fintype.card β := by
  classical
  have hl : LinearIndependent ℝ x := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    by_contra hbad
    let T := (univ : Finset ι).filter fun j => g j≠0
    have hT : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
    obtain ⟨j,hj,hmin⟩ := T.exists_min_image sz hT
    have hneq : g j≠0 := (mem_filter.mp hj).2
    have z (b : β) : (∑ a, g a*x a b)=0 := by
      have hb := congrFun hg b
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hb
    have z' : (∑ a, g a*(∑ b,x a b*y j b))=0 := by
      calc
        _ = ∑ b, ∑ a, (g a*x a b)*y j b := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b hb
          apply Finset.sum_congr rfl; intro a ha
          ring
        _ = 0 := by simp_rw [←Finset.sum_mul,z,zero_mul];simp
    rw [Finset.sum_eq_single j] at z'
    · exact (mul_ne_zero hneq (diag j)) z'
    · intro c hc hcj
      by_cases hgc:g c=0
      · simp [hgc]
      · have hct : c∈T := mem_filter.mpr ⟨mem_univ _,hgc⟩
        rw [cross c j hcj (hmin c hct),mul_zero]
    · simp
  simpa [Module.finrank_fintype_fun_eq_card] using hl.fintype_card_le_finrank

private def ent {β : Type} [DecidableEq β] (G : Finset β) (c : ℝ) : Option β → ℝ
  | none => c
  | some e => if e∈G then 1 else 0

private lemma count_affine {β : Type} [Fintype β] [DecidableEq β] (G H:Finset β) (c : ℝ) :
    (∑ e, ent G c e*ent H 1 e) = c+((G∩H).card:ℝ) := by
  classical
  rw [Fintype.sum_option]
  simp only [ent,mul_one]
  congr 1
  calc
    _ = ∑ e:β, if e∈G∩H then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hG:e∈G <;> by_cases hH:e∈H <;> simp [hG,hH]
    _ = _ := by
      have hf : (univ.filter (fun e:β => e∈G∩H))=G∩H := by ext e; simp
      rw [Finset.sum_boole,hf]

private def cutRoot (g r : ℕ) : ℝ := if g=r then 1 else -(r:ℝ)

private lemma root_self_nonzero (g r : ℕ) : cutRoot g r + (g:ℝ) ≠ 0 := by
  by_cases h:g=r
  · rw [cutRoot,if_pos h]
    have := Nat.cast_nonneg (α:=ℝ) g
    linarith
  · rw [cutRoot,if_neg h]
    have h' : (g:ℝ)≠(r:ℝ) := by exact_mod_cast h
    exact fun hz => h' (by linarith)

private def feature {β : Type} [DecidableEq β] (G : Finset β) (c₁ c₂ c₃ : ℝ)
    (t : Option β × Option β × Option β) : ℝ :=
  ent G c₁ t.1 * ent G c₂ t.2.1 * ent G c₃ t.2.2

private lemma triple_expand {α : Type} [Fintype α] (f g h : α→ℝ) :
    (∑ i,f i)*(∑ j,g j)*(∑ k,h k)=∑ i,∑ j,∑ k,f i*g j*h k := by
  rw [Fintype.sum_mul_sum f g, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_mul_sum]

private lemma cubic {β : Type} [Fintype β] [DecidableEq β] (G H:Finset β) (a b c : ℝ) :
    (∑ t, feature G a b c t * feature H 1 1 1 t) =
     (a+((G∩H).card:ℝ))*(b+((G∩H).card:ℝ))*(c+((G∩H).card:ℝ)) := by
  classical
  rw [←count_affine G H a, ←count_affine G H b, ←count_affine G H c]
  rw [triple_expand]
  simp only [Fintype.sum_prod_type,feature]
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  apply Finset.sum_congr rfl;intro k hk
  ring

/-- A nonuniform three-intersection Ray-Chaudhuri-Wilson bound. The proof
chooses the affine factors according to each row's own size, and orders
rows by that size. It remains valid when a row itself is one of the three
allowed sizes (and even when some of the three sizes coincide). -/
theorem three_sizes_bound {β : Type} [Fintype β] [DecidableEq β] (F:Finset (Finset β))
    (a b c : ℕ) (h : ∀ G∈F,∀ H∈F,G≠H →
        (G∩H).card=a ∨ (G∩H).card=b ∨ (G∩H).card=c) :
    F.card ≤ (Fintype.card β+1)^3 := by
  classical
  let sz : F→ℕ := fun G => G.val.card
  let X : F→(Option β × Option β × Option β)→ℝ := fun G =>
    feature G.val (cutRoot (sz G) a) (cutRoot (sz G) b) (cutRoot (sz G) c)
  let Y : F→(Option β × Option β × Option β)→ℝ := fun G => feature G.val 1 1 1
  have diag (G:F) : (∑ t, X G t*Y G t)≠0 := by
    dsimp only [X,Y]
    rw [cubic,Finset.inter_self]
    exact mul_ne_zero (mul_ne_zero (root_self_nonzero _ _) (root_self_nonzero _ _))
      (root_self_nonzero _ _)
  have cross (G H:F) (hne:G≠H) (hs:sz H≤sz G) : (∑ t,X G t*Y H t)=0 := by
    have hne' : G.val≠H.val := fun h => hne (Subtype.ext h)
    have hn : (G.val∩H.val).card ≠ G.val.card := by
      intro h'
      have h1 : G.val∩H.val=G.val :=
        Finset.eq_of_subset_of_card_le inter_subset_left h'.ge
      have h2 : G.val⊆H.val := by
        intro e he
        exact (mem_inter.mp ((congrArg (fun A : Finset β => e∈A) h1).mpr he)).2
      exact hne' (Finset.eq_of_subset_of_card_le h2 hs)
    have cancel (r:ℕ) (hr:(G.val∩H.val).card=r) :
        cutRoot (sz G) r + ((G.val∩H.val).card:ℝ)=0 := by
      have h' : sz G ≠ r := by
        intro eq; exact hn (hr.trans eq.symm)
      simp [cutRoot,h',hr]
    dsimp only [X,Y]
    rw [cubic]
    rcases h _ G.property _ H.property hne' with h₁|h₁|h₁
    · rw [cancel a h₁];ring
    · rw [cancel b h₁];ring
    · rw [cancel c h₁];ring
  have hcard := skew_rank_bound sz X Y diag cross
  rw [Fintype.card_coe] at hcard
  simpa [Fintype.card_prod,Fintype.card_option,pow_succ,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] using hcard

/-- Small square grids have 4,12,24 edges; no assumption on the sizes of
the ambient member graphs is needed for this bound. -/
theorem grid_small_sizes_bound {n:ℕ} {F:Finset (Graph n)}
    (h:∀ G∈F,∀ H∈F,G≠H → (G∩H).card=4 ∨ (G∩H).card=12 ∨ (G∩H).card=24) :
    F.card≤(n+1)^6 := by
  have hh := three_sizes_bound F 4 12 24 h
  have he : Fintype.card (Edge n)=n*n := by simp [Edge,Vtx]
  rw [he] at hh
  calc
    _ ≤ (n*n+1)^3 := hh
    _ ≤ ((n+1)^2)^3 := by
      apply Nat.pow_le_pow_left
      nlinarith
    _ = _ := by ring

end SSGraphIntersections
