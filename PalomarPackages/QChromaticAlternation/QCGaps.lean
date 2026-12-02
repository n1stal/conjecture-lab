module
public import QCOrientation
public import QCStableIE
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V E:Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem gapColor_proper (uv:E→Edge V) (A:Finset E)
    (hn:∀e∈A,(uv e).1≠(uv e).2)
    (σ:Perm V) (g:Fin (Fintype.card V)→ℕ) :
    Proper uv A (gapColor σ (representative uv A σ) g) := by
  let τ:=representative uv A σ
  let f:=gapColor σ τ g
  have hs : sortPerm f τ=σ := gapColor_sorted _ _ _
  have heq:=representative_spec uv A σ
  intro e he hh
  change f (uv e).1 = f (uv e).2 at hh
  have hne : σ.symm (uv e).1 ≠ σ.symm (uv e).2 := fun h => hn e he (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hkey: keyLT f τ (uv e).1 (uv e).2 := by
      apply (sortPerm_iff f τ _ _).mp; rw [hs]; exact hlt
    rcases hkey with h|⟨_,h⟩
    · exact lt_irrefl _ (hh ▸ h)
    · exact lt_asymm h ((heq e he).mp hlt)
  · have hkey: keyLT f τ (uv e).2 (uv e).1 := by
      apply (sortPerm_iff f τ _ _).mp; rw [hs]; exact hgt
    rcases hkey with h|⟨_,h⟩
    · exact lt_irrefl _ (hh ▸ h)
    · exact (not_lt_of_gt hgt) ((heq e he).mpr h)

noncomputable def properPerm (uv:E→Edge V) (A:Finset E) (f:V→ℕ) : Perm V :=
  let σ0:=sortPerm f (Fintype.equivFin V).symm
  sortPerm f (representative uv A σ0)

theorem properPerm_reps (uv:E→Edge V) (A:Finset E) (f:V→ℕ)
    (hf:Proper uv A f) :
    representative uv A (properPerm uv A f) =
      representative uv A (sortPerm f (Fintype.equivFin V).symm) := by
  apply representative_eq uv A
  exact sort_orderEq uv A f hf _ _

theorem properPerm_sorted (uv:E→Edge V) (A:Finset E) (f:V→ℕ)
    (hf:Proper uv A f) : sortPerm f (representative uv A (properPerm uv A f)) = properPerm uv A f := by
  rw [properPerm_reps uv A f hf]
  rfl

theorem properPerm_unique (uv:E→Edge V) (A:Finset E) (f:V→ℕ)
    (hf:Proper uv A f) (σ:Perm V)
    (hs:sortPerm f (representative uv A σ)=σ) :
    properPerm uv A f = σ := by
  have he:OrderEq uv A (sortPerm f (Fintype.equivFin V).symm) σ := by
    rw [←hs]
    exact sort_orderEq uv A f hf _ _
  change sortPerm f (representative uv A (sortPerm f (Fintype.equivFin V).symm))=σ
  rw [representative_eq uv A he]
  exact hs

def extractGap (σ τ:Perm V) (f:V→ℕ) (i:Fin (Fintype.card V)) : ℕ :=
  if h : 0 < i.val then f (σ i) - f (σ (prev i h)) - tieGap σ τ i else f (σ i)

theorem sorted_gap_bound (σ τ:Perm V) (f:V→ℕ)
    (hs:sortPerm f τ=σ) (i:Fin (Fintype.card V)) (hi:0 < i.val) :
    f (σ (prev i hi)) + tieGap σ τ i ≤ f (σ i) := by
  have hk:=sortPerm_sorted f τ (prev_lt i hi)
  rw [hs] at hk
  rcases hk with hl|⟨he,ht⟩
  · unfold tieGap
    split
    · split <;> omega
    · omega
  · have hnot := not_lt_of_gt ht
    simp [tieGap,hi,hnot,he]

theorem gap_extract_roundtrip (σ τ:Perm V) (f:V→ℕ)
    (hs:sortPerm f τ=σ) :
    gapColor σ τ (extractGap σ τ f)=f := by
  funext v
  obtain ⟨i,rfl⟩:=σ.surjective v
  rw [gapColor_apply]
  apply cum_unique (fun j=>extractGap σ τ f j+tieGap σ τ j) (fun j=>f (σ j))
  · intro j hj
    simp [extractGap,tieGap,hj]
  · intro j hj
    have hb:=sorted_gap_bound σ τ f hs j hj
    simp only [extractGap,hj,dite_true]
    omega

theorem extract_gap_roundtrip (σ τ:Perm V) (g:Fin (Fintype.card V)→ℕ) :
    extractGap σ τ (gapColor σ τ g)=g := by
  funext i
  unfold extractGap
  split
  · rename_i hi
    rw [gapColor_apply,gapColor_apply,cum_prev _ i hi]
    omega
  · rename_i hi
    rw [gapColor_apply,cum_zero _ i (by omega)]
    simp [tieGap,hi]

noncomputable def properGapEquiv (uv:E→Edge V) (A:Finset E)
    (hn:∀e∈A,(uv e).1≠(uv e).2) :
    {f:V→ℕ // Proper uv A f} ≃
      Perm V × (Fin (Fintype.card V)→ℕ) where
  toFun f :=
    let σ:=properPerm uv A f.val
    (σ,extractGap σ (representative uv A σ) f.val)
  invFun p := ⟨gapColor p.1 (representative uv A p.1) p.2,gapColor_proper uv A hn p.1 p.2⟩
  left_inv f := by
    apply Subtype.ext
    exact gap_extract_roundtrip _ _ _ (properPerm_sorted uv A f.val f.property)
  right_inv p := by
    obtain ⟨σ,g⟩:=p
    have hs:properPerm uv A (gapColor σ (representative uv A σ) g)=σ :=
      properPerm_unique uv A _ (gapColor_proper uv A hn σ g) σ (gapColor_sorted _ _ _)
    change (properPerm uv A (gapColor σ (representative uv A σ) g),
      extractGap (properPerm uv A (gapColor σ (representative uv A σ) g))
        (representative uv A (properPerm uv A (gapColor σ (representative uv A σ) g)))
        (gapColor σ (representative uv A σ) g))=(σ,g)
    rw [hs,extract_gap_roundtrip]

end QC
