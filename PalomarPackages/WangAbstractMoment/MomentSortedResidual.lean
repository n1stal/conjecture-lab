module
public import MomentWeightedSplitting
public import MomentRegularity
public import Mathlib.Data.Finset.Sort

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
variable {I:Type*} [Fintype I] [DecidableEq I]

structure ResidualData (v:I→ℝ)(i0:I)(k:ℕ) where
  y:ℕ→ℝ
  r:ℕ→ℝ
  hy0:∀j<k,0<y j
  hytop:∀j<k,y j<(v i0)^2
  hs:∀ i j,i<j → j<k → y i<y j
  hcls:∀i≠i0,v i=0∨∃j<k,(v i)^2=y j
  hrep:∀j<k,∀i,(v i)^2=y j → v i=r j
  hrsq:∀j<k,(r j)^2=y j
  hex:∀j<k,∃i,(v i)^2=y j

theorem sorted_residual_exists (v:I→ℝ)(i0:I)(k:ℕ)
    (ha:1<v i0)(hmin:∀i,-1≤v i)(hmax:∀i,v i≤v i0)
    (huniq:∀i,v i=v i0 → i=i0)
    (heq:∀i j,(v i)^2=(v j)^2 → v i=v j)
    (hcard:(nonzeroSquares v).card=k+1):
    Nonempty (ResidualData v i0 k):=by
  classical
  let S:=(nonzeroSquares v).erase ((v i0)^2)
  have htop:(v i0)^2∈nonzeroSquares v:=(nonzeroSquares_mem v _).mpr ⟨i0,by linarith,rfl⟩
  have hS:S.card=k:=by dsimp[S];rw[card_erase_of_mem htop,hcard];omega
  let e:=S.orderIsoOfFin hS
  let y:ℕ→ℝ:=fun j=>if hj:j<k then (e ⟨j,hj⟩:ℝ) else 0
  have hyS(j:ℕ)(hj:j<k):y j∈S:=by
    dsimp[y]
    rw [dite_eq_left hj]
    exact (e ⟨j,hj⟩).property
  have hsurj(z:ℝ)(hz:z∈S):∃j<k,y j=z:=by
    let j:=e.symm ⟨z,hz⟩
    refine ⟨j,j.isLt,?_⟩
    dsimp[y]
    rw [ite_eq_left j.isLt]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  have hyex(j:ℕ)(hj:j<k):∃i,v i≠0∧(v i)^2=y j:=
    (nonzeroSquares_mem v _).mp ((mem_erase.mp (hyS j hj)).2)
  let r:ℕ→ℝ:=fun j=>if hj:j<k then v (Classical.choose (hyex j hj)) else 0
  have hr(j:ℕ)(hj:j<k):(r j)^2=y j:=by
    dsimp[r];rw [dite_eq_left hj];exact (Classical.choose_spec (hyex j hj)).2
  have hmaxsq(i:I):(v i)^2≤(v i0)^2:=by
    have hh:=mul_nonneg (sub_nonneg.mpr (hmax i)) (show 0≤v i0+v i by linarith [hmin i])
    nlinarith
  refine ⟨⟨y,r,?_,?_,?_,?_,?_,hr,?_⟩⟩
  · intro j hj
    obtain ⟨i,hi,he⟩:=hyex j hj
    rw [←he]
    exact sq_pos_of_ne_zero hi
  · intro j hj
    obtain ⟨i,_,he⟩:=hyex j hj
    rw [←he]
    exact lt_of_le_of_ne (hmaxsq i) (by
      rw [he]
      exact (mem_erase.mp (hyS j hj)).1)
  · intro i j hij hj
    dsimp[y]
    rw [dite_eq_left (hij.trans hj),dite_eq_left hj]
    exact e.strictMono (show (⟨i,hij.trans hj⟩:Fin k)<⟨j,hj⟩ from hij)
  · intro i hi
    by_cases h:v i=0
    · exact Or.inl h
    · have hne:(v i)^2≠(v i0)^2:=fun h=>hi (huniq i (heq i i0 h))
      have hv:(v i)^2∈S:=mem_erase.mpr ⟨hne,(nonzeroSquares_mem v _).mpr ⟨i,h,rfl⟩⟩
      obtain ⟨j,hj,hy⟩:=hsurj _ hv
      exact Or.inr ⟨j,hj,hy.symm⟩
  · intro j hj i hi
    dsimp[r]
    rw [dite_eq_left hj]
    exact heq i _ (hi.trans (Classical.choose_spec (hyex j hj)).2.symm)
  · intro j hj
    obtain ⟨i,_,he⟩:=hyex j hj
    exact ⟨i,he⟩

omit [Fintype I] [DecidableEq I] in
theorem residual_injective (v:I→ℝ)(i0:I)(k:ℕ)(R:ResidualData v i0 k):
    Function.Injective (fun i:Fin k=>R.y i):=by
  intro i j he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact (ne_of_lt (R.hs i j h j.isLt)) he
  · exact (ne_of_lt (R.hs j i h i.isLt)) he.symm

#print axioms sorted_residual_exists
end WangMomentSharp
