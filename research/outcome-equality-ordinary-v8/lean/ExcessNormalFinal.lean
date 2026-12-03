module
public import ExcessNormalMerge
public import ExcessSplit
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
variable {n:ℕ}
theorem normal_pair (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(M:AnchorOnly f)(i j:C n)(ne:i≠j):
    fAA f i j+fAA f j i=0:=by
  have h:=N _ _ (merge_spare i j ne)
  rw[anchor_score f M,corner_merged f i j ne,normal_diag f H N M] at h
  linarith
theorem normal_split (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(M:AnchorOnly f)(i j:C n)(g:goes i j):
    fAA f j i=fAA f i i∧fAA f j i=fAA f j j:=by
  have h:=N _ _ (splitB_tight i j g)
  rw[anchor_score f M,corner_col,normal_diag f H N M] at h
  have h':=N _ _ (splitA_tight i j g)
  rw[anchor_score f M,corner_row,normal_diag f H N M] at h'
  exact ⟨by linarith,by linarith⟩
theorem normal_diag_eq (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(M:AnchorOnly f)(i j:C n):
    fAA f i i=fAA f j j:=by
  by_cases ne:i=j
  · simp[ne]
  · rcases goes_total ne with h|h
    · have t:=normal_split f H N M i j h;exact t.1.symm.trans t.2
    · have t:=normal_split f H N M j i h;exact t.2.symm.trans t.1
theorem anchor_zero (f:Arr (X n) (Y n))(H:ℝ)(N:TightNormal f H)(M:AnchorOnly f):
    ∀i j,fAA f i j=0:=by
  let i:C n:=⟨1,by omega⟩
  let j:C n:=⟨0,by omega⟩
  let l:C n:=⟨2,by omega⟩
  have g:goes j i:=by simp[goes,i,j]
  have h:goes i l:=by simp[goes,i,l]
  have ij:i≠j:=(goes_ne g).symm
  have il:i≠l:=goes_ne h
  have jl:j≠l:=by intro q;exact goes_asym g (q.symm ▸ h)
  have v:=N _ _ (splitBoth_tight i j l g h)
  rw[anchor_score f M,corner_double f i j l ij il jl,normal_diag f H N M] at v
  rw[(normal_split f H N M j i g).2,(normal_split f H N M i l h).1] at v
  have zero:fAA f i i=0:=by linarith
  have D(a:C n):fAA f a a=0:=(normal_diag_eq f H N M a i).trans zero
  intro a b
  by_cases e:a=b
  · subst b;exact D a
  · rcases goes_total e with g|g
    · have z:=normal_pair f H N M a b e
      have d: fAA f b a=0:=(normal_split f H N M a b g).1.trans (D a)
      linarith
    · exact (normal_split f H N M b a g).1.trans (D b)
theorem full_normal(n:ℕ):normalProperty (C:=C n) (w n):=by
  intro f H N
  let R:=residual f H
  let K:=H+Gamma f H*((12+n:ℕ)-1:ℝ)
  have NR:TightNormal R K:=residual_normal f H N
  have M:AnchorOnly R:=anchor_only R K NR (Acoef f) (Bcoef f) (residual_match f H N)
  have h(p:X n×Y n):R p=0:=by
    rcases p with ⟨x,y⟩
    cases x with
    | inl i =>
      cases y with
      | inl j=>exact anchor_zero R K NR M i j
      | inr t=>exact M.AB i t
    | inr p =>
      cases y with
      | inl j=>exact M.EA p j
      | inr t=>exact M.EB p t
  refine ⟨-Gamma f H,fun p=>?_⟩
  exact sub_eq_zero.mp (h p)
#print axioms full_normal
end
end ExcessSharp
