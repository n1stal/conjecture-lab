module
public import SharpResidueCore
@[expose] public section
namespace DouaiSharp
open Finset
variable {I J C:Type*} [DecidableEq I] [DecidableEq C]
set_option linter.unusedSectionVars false

theorem residual_remove_zero (A S:Finset I) (b:I→ℝ)
    (hS:S⊆A) (hb:∀ i∈A,0≤b i) (hz:∀ i∈A,i∉S→b i=0) :
    residual A b=residual S b := by
  by_cases hs:S.Nonempty
  · have ha:A.Nonempty := hs.mono hS
    have hsum : ∑i∈S,b i = ∑i∈A,b i := sum_subset hS hz
    obtain ⟨m,hm,hmax⟩ := exists_mem_eq_sup' ha b
    obtain ⟨s,hsm,hsmax⟩ := exists_mem_eq_sup' hs b
    have hsup : A.sup' ha b = S.sup' hs b := by
      apply le_antisymm
      · rw [hmax,hsmax]
        by_cases hms:m∈S
        · rw [←hsmax]
          exact le_sup' b hms
        · rw [hz m hm hms]
          exact hb s (hS hsm)
      · rw [hsmax]
        exact le_sup' b (hS hsm)
    rw [residual,dite_eq_left ha,residual,dite_eq_left hs,hsup,hsum]
  · have he:S=∅ := not_nonempty_iff_eq_empty.mp hs
    have hz' : ∀ i∈A,b i=0 := fun i hi=>hz i hi (by simp [he])
    have h := residual_sq_le A b hb
    have hs0 : ∑ i∈A,(b i)^2=0 := by apply sum_eq_zero; intro i hi; rw [hz' i hi]; norm_num
    rw [hs0] at h
    have hr:residual A b=0 := by nlinarith [sq_nonneg (residual A b)]
    rw [hr,he]; simp [residual]

theorem penalty_remove_zero (A S:Finset I) (c:I→C) (b:I→ℝ)
    (hS:S⊆A) (hb:∀ i∈A,0≤b i) (hz:∀ i∈A,i∉S→b i=0) :
    penalty A c b=penalty S c b := by
  unfold penalty
  calc
    _=∑ r∈A.image c,(residual (S.filter (c ·=r)) b)^2 := by
      apply sum_congr rfl
      intro r hr
      congr 1
      apply residual_remove_zero
      · intro i hi
        exact mem_filter.mpr ⟨hS (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
      · exact fun i hi=>hb i (mem_filter.mp hi).1
      · intro i hi hn
        exact hz i (mem_filter.mp hi).1 (fun his=>hn (mem_filter.mpr ⟨his,(mem_filter.mp hi).2⟩))
    _=_ := by
      symm
      apply sum_subset (image_subset_image hS)
      intro r hr hn
      have he:S.filter (c ·=r)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hn (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
      simp [he,residual]

theorem residual_image_eq (T:Finset J) (f:J→I) (hf:Set.InjOn f ↑T) (b:I→ℝ) :
    residual (T.image f) b=residual T (b∘f) := by
  by_cases hT:T.Nonempty
  · have hI:(T.image f).Nonempty := hT.image f
    have hsum : ∑ i∈T.image f,b i = ∑ j∈T,b (f j) := sum_image (fun a ha b hb h=>hf ha hb h)
    obtain ⟨m,hm,hmax⟩ := exists_mem_eq_sup' hI b
    obtain ⟨s,hs,hsmax⟩ := exists_mem_eq_sup' hT (b∘f)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have hsup : (T.image f).sup' hI b = T.sup' hT (b∘f) := by
      apply le_antisymm
      · rw [hmax]
        exact le_sup' (b∘f) hj
      · rw [hsmax]
        exact le_sup' b (mem_image_of_mem f hs)
    rw [residual,dite_eq_left hI,residual,dite_eq_left hT,hsup,hsum]
    rfl
  · simp [not_nonempty_iff_eq_empty.mp hT,residual]

theorem penalty_image_eq (T:Finset J) (f:J→I) (hf:Set.InjOn f ↑T) (c:I→C) (b:I→ℝ) :
    penalty (T.image f) c b=penalty T (c∘f) (b∘f) := by
  unfold penalty
  rw [image_image]
  apply sum_congr rfl
  intro r hr
  have he : (T.image f).filter (c ·=r) = (T.filter fun j=>c (f j)=r).image f := by
    ext i
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hc⟩
      exact ⟨j,⟨hj,hc⟩,rfl⟩
    · rintro ⟨j,⟨hj,hc⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,hc⟩
  rw [he,residual_image_eq _ f (fun a ha b hb h=>hf (mem_filter.mp ha).1 (mem_filter.mp hb).1 h)]
  rfl

noncomputable def positivePick (A:Finset I) (b:I→ℝ) (d:ℕ)
    (e:Fin (d+1)≃↥(A.filter fun i=>0<b i)) (i:ℕ) : I :=
  (e (Fin.ofNat (d+1) i)).val

theorem penalty_reindex_positive (A:Finset I) (c:I→C) (b:I→ℝ)
    (hb:∀ i∈A,0≤b i) (d:ℕ) (e:Fin (d+1)≃↥(A.filter fun i=>0<b i)) :
    let pick:ℕ→I := fun i=>(e (Fin.ofNat (d+1) i)).val
    penalty A c b=penalty (range (d+1)) (fun i=>c (pick i)) (fun i=>b (pick i)) := by
  change _=penalty (range (d+1)) (c∘positivePick A b d e) (b∘positivePick A b d e)
  let S := A.filter fun i=>0<b i
  let pick := positivePick A b d e
  have hp : Set.InjOn pick ↑(range (d+1)) := by
    intro i hi j hj he
    have hfin : Fin.ofNat (d+1) i=Fin.ofNat (d+1) j := e.injective (Subtype.ext he)
    have hval := congrArg Fin.val hfin
    change i%(d+1)=j%(d+1) at hval
    rw [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at hval
    exact hval
  have himage:(range (d+1)).image pick=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      exact (e (Fin.ofNat (d+1) i)).property
    · intro hx
      let j := e.symm ⟨x,hx⟩
      apply mem_image.mpr
      refine ⟨j.val,mem_range.mpr j.isLt,?_⟩
      have hfin:Fin.ofNat (d+1) j.val=j := by
        ext
        exact Nat.mod_eq_of_lt j.isLt
      change (e (Fin.ofNat (d+1) j.val)).val=x
      rw [hfin]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  change penalty A c b = penalty (range (d+1)) (c∘pick) (b∘pick)
  rw [←penalty_image_eq _ pick hp,himage]
  apply penalty_remove_zero
  · exact filter_subset _ _
  · exact hb
  · intro i hi hn
    apply le_antisymm _ (hb i hi)
    exact le_of_not_gt (fun hpos=>hn (mem_filter.mpr ⟨hi,hpos⟩))
end DouaiSharp
#print axioms DouaiSharp.penalty_reindex_positive
