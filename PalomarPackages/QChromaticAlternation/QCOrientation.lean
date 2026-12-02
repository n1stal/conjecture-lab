module
public import QCSort
public import QCClassWeights
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

def OrderEq (uv:E→Edge V) (A:Finset E) (σ τ:Perm V) : Prop :=
  ∀ e∈A, σ.symm (uv e).1 < σ.symm (uv e).2 ↔ τ.symm (uv e).1 < τ.symm (uv e).2

theorem orderEq_refl (uv:E→Edge V) (A:Finset E) (σ:Perm V) : OrderEq uv A σ σ :=
  fun _ _ => Iff.rfl
theorem orderEq_symm (uv:E→Edge V) (A:Finset E) {σ τ:Perm V} (h:OrderEq uv A σ τ) :
    OrderEq uv A τ σ := fun e he => (h e he).symm
theorem orderEq_trans (uv:E→Edge V) (A:Finset E) {σ τ π:Perm V}
    (h:OrderEq uv A σ τ) (h':OrderEq uv A τ π) : OrderEq uv A σ π :=
  fun e he => (h e he).trans (h' e he)

noncomputable def representative (uv:E→Edge V) (A:Finset E) (σ:Perm V) : Perm V :=
  Classical.choose (show ∃ τ,OrderEq uv A σ τ from ⟨σ,orderEq_refl uv A σ⟩)

theorem representative_spec (uv:E→Edge V) (A:Finset E) (σ:Perm V) :
    OrderEq uv A σ (representative uv A σ) :=
  Classical.choose_spec (show ∃ τ,OrderEq uv A σ τ from ⟨σ,orderEq_refl uv A σ⟩)

theorem representative_eq (uv:E→Edge V) (A:Finset E) {σ τ:Perm V}
    (h:OrderEq uv A σ τ) : representative uv A σ = representative uv A τ := by
  have he : (fun π => OrderEq uv A σ π) = (fun π => OrderEq uv A τ π) := by
    funext π
    exact propext ⟨fun hp => orderEq_trans uv A (orderEq_symm uv A h) hp,
      fun hp => orderEq_trans uv A h hp⟩
  have aux : ∀ {P Q : Perm V → Prop} (hP : ∃ p,P p) (hQ : ∃ p,Q p), P=Q →
      Classical.choose hP=Classical.choose hQ := by
    intro P Q hP hQ hPQ
    subst Q
    rfl
  exact aux _ _ he

theorem sort_rank_iff_ne (f:V→ℕ) (τ:Perm V) (x y:V) (h:f x≠f y) :
    (sortPerm f τ).symm x < (sortPerm f τ).symm y ↔ f x < f y := by
  rw [sortPerm_iff]
  simp [keyLT,h]

theorem sort_orderEq (uv:E→Edge V) (A:Finset E) (f:V→ℕ)
    (hf:∀e∈A,f (uv e).1 ≠ f (uv e).2) (σ τ:Perm V) :
    OrderEq uv A (sortPerm f σ) (sortPerm f τ) := by
  intro e he
  rw [sort_rank_iff_ne f σ _ _ (hf e he), sort_rank_iff_ne f τ _ _ (hf e he)]

def prev {n:ℕ} (i:Fin n) (_h:0<i.val) : Fin n :=
  ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
theorem prev_lt {n:ℕ} (i:Fin n) (h:0<i.val) : prev i h < i := by
  change i.val - 1 < i.val
  omega

def cum {n:ℕ} (g:Fin n→ℕ) (i:Fin n) : ℕ :=
  ∑ k ∈ univ.filter (fun k:Fin n=>k≤i),g k

theorem cum_zero {n:ℕ} (g:Fin n→ℕ) (i:Fin n) (hi:i.val=0) :
    cum g i = g i := by
  unfold cum
  have h : univ.filter (fun k : Fin n => k ≤ i) = {i} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro hk
      apply Fin.ext
      have hh : k.val ≤ i.val := hk
      omega
    · rintro rfl
      exact le_rfl
  rw [h,sum_singleton]

theorem cum_prev {n:ℕ} (g:Fin n→ℕ) (i:Fin n) (hi:0<i.val) :
    cum g i = cum g (prev i hi) + g i := by
  unfold cum
  have h : univ.filter (fun k:Fin n=>k≤i) =
      insert i (univ.filter (fun k:Fin n=>k≤prev i hi)) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    have hv : (prev i hi).val=i.val-1 := rfl
    constructor
    · intro h
      by_cases hk : k=i
      · exact Or.inl hk
      · right
        have hv' : k.val≠i.val := fun hh => hk (Fin.ext hh)
        change k.val ≤ (prev i hi).val
        change k.val ≤ i.val at h
        omega
    · rintro (rfl|h)
      · exact le_rfl
      · exact h.trans (le_of_lt (prev_lt i hi))
  rw [h,sum_insert]
  · omega
  · simp only [mem_filter,mem_univ,true_and]
    exact not_le.mpr (prev_lt i hi)

theorem cum_unique {n:ℕ} (g f:Fin n→ℕ)
    (h0:∀i,i.val=0→f i=g i) (hs:∀i (hi:0<i.val),f i=f (prev i hi)+g i) :
    ∀i,cum g i=f i := by
  have H : ∀ k (i:Fin n),i.val=k → cum g i=f i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hk
      by_cases hz:i.val=0
      · rw [cum_zero g i hz,h0 i hz]
      · have hi:0<i.val:=Nat.pos_of_ne_zero hz
        rw [cum_prev g i hi,ih (prev i hi).val (by
          have hh : (prev i hi).val < i.val := prev_lt i hi
          omega) _ rfl,hs i hi]
  intro i
  exact H i.val i rfl

theorem pairwise_of_prev {n:ℕ} {D:Type*} (R:D→D→Prop)
    (htrans:∀{a b c},R a b→R b c→R a c) (f:Fin n→D)
    (h:∀ i (hi:0<i.val),R (f (prev i hi)) (f i)) :
    ∀ i j:Fin n,i<j→R (f i) (f j) := by
  intro i
  have H : ∀ k (j:Fin n),j.val=k→i<j→R (f i) (f j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hk hij
      have hj:0<j.val := by exact lt_of_le_of_lt (Nat.zero_le _) hij
      have hip:i ≤ prev j hj := by
        change i.val≤j.val-1
        change i.val<j.val at hij
        omega
      rcases eq_or_lt_of_le hip with he|hl
      · rw [he]
        exact h j hj
      · exact htrans (ih (prev j hj).val (by
          have hh : (prev j hj).val < j.val := prev_lt j hj
          omega) _ rfl hl) (h j hj)
  intro j hij
  exact H j.val j rfl hij

def tieGap (σ τ:Perm V) (i:Fin (Fintype.card V)) : ℕ :=
  if h:0<i.val then if τ.symm (σ (prev i h)) < τ.symm (σ i) then 1 else 0 else 0

def gapColor (σ τ:Perm V) (g:Fin (Fintype.card V)→ℕ) : V→ℕ :=
  fun v=>cum (fun i=>g i+tieGap σ τ i) (σ.symm v)

theorem gapColor_apply (σ τ:Perm V) (g:Fin (Fintype.card V)→ℕ)
    (i:Fin (Fintype.card V)) :
    gapColor σ τ g (σ i) = cum (fun j=>g j+tieGap σ τ j) i := by simp [gapColor]

theorem gapColor_sorted (σ τ:Perm V) (g:Fin (Fintype.card V)→ℕ) :
    sortPerm (gapColor σ τ g) τ = σ := by
  apply sortPerm_unique
  apply pairwise_of_prev (keyLT (gapColor σ τ g) τ) (key_trans _ _) σ
  intro i hi
  unfold keyLT
  rw [gapColor_apply,gapColor_apply,cum_prev _ i hi]
  have hne : τ.symm (σ (prev i hi)) ≠ τ.symm (σ i) := fun h =>
    (ne_of_lt (prev_lt i hi)) (σ.injective (τ.symm.injective h))
  rcases lt_or_gt_of_ne hne with hlt|hgt
  ·
    left
    simp [tieGap,hi,hlt]
  ·
    have hnlt : ¬ τ.symm (σ (prev i hi)) < τ.symm (σ i) := not_lt_of_gt hgt
    simp only [tieGap,hi,dite_true,hnlt,ite_false,add_zero]
    by_cases hg:g i=0
    · right; simp [hg,hgt]
    · left; exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hg)

end QC
