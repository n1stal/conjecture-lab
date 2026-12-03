module
public import ExcessMerge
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
attribute [local instance] Classical.propDecidable
variable {n:ℕ}
def ownSafe (i j l:C n)(p:P):C n:=pal p (Classical.choose (pal_avoid p i j l))
theorem ownSafe_allowed (i j l:C n)(p:P):allowed p (ownSafe i j l p):=⟨_,rfl⟩
theorem ownSafe_ne (i j l:C n)(p:P):ownSafe i j l p≠i∧ownSafe i j l p≠j∧ownSafe i j l p≠l:=Classical.choose_spec (pal_avoid p i j l)
theorem splitB_tight (i j:C n)(g:goes i j):
    loss (w n) (aw id (fun _=>i)) (bw (merge i j) (mergeSafe i j))=1:=by
  have ne:=goes_ne g
  apply tightAA _ _ _ _ i i
  · intro H;exact ne (by simpa[merge] using H.1 rfl)
  · intro x y notpair
    constructor
    · intro h;subst y
      have hx:x≠i:=fun h=>notpair (by subst x;rfl)
      simp[merge,hx]
    · intro go e
      change x=merge i j y at e
      by_cases hy:y=i
      · subst y;rw[merge_at] at e;subst x
        exact goes_asym g go
      · rw[merge_else hy] at e;exact goes_ne go e
  · exact spareEA i j ne
  · exact idAB _ (mergeSafe_tag i j)
  · exact spareEB _ _ (fun t=>(mergeSafe_ne i j t).1)
theorem splitA_tight (i j:C n)(g:goes i j):
    loss (w n) (aw (merge j i) (ownSafe j j j)) (bw id (fun _=>j))=1:=by
  have ne:=goes_ne g
  apply tightAA _ _ _ _ j j
  · intro H;exact ne (by simpa[merge] using H.1 rfl)
  · intro x y notpair
    constructor
    · intro h;subst y
      have hx:x≠j:=fun h=>notpair (by subst x;rfl)
      simp[merge,hx]
    · intro go e
      change merge j i x=y at e
      by_cases hx:x=j
      · subst x;rw[merge_at] at e;subst y
        exact goes_asym g go
      · rw[merge_else hx] at e;exact goes_ne go e
  · exact idEA _ (ownSafe_allowed j j j)
  · intro x t e;exact (merge_no ne.symm x e).elim
  · intro p t;exact (ownSafe_ne j j j p).1
theorem splitBoth_tight (i j l:C n)(g:goes j i)(h:goes i l):
    loss (w n) (aw (merge i j) (ownSafe i j l)) (bw (merge i l) (fun _=>i))=1:=by
  have ij:i≠j:=(goes_ne g).symm
  have il:i≠l:=goes_ne h
  have jl:j≠l:=by intro he;subst l;exact goes_asym g h
  apply tightAA _ _ _ _ i i
  · intro H;exact jl (by simpa[merge] using H.1 rfl)
  · intro x y notpair
    constructor
    · intro e;subst y
      have ex:x≠i:=fun q=>notpair (by subst x;rfl)
      simp[merge,ex]
    · intro go eq
      by_cases ex:x=i
      · subst x
        have ey:y≠i:=fun q=>notpair (by subst y;rfl)
        rw[merge_at,merge_else ey] at eq;subst y
        exact goes_asym g go
      · by_cases ey:y=i
        · subst y;rw[merge_else ex,merge_at] at eq;subst x
          exact goes_asym h go
        · rw[merge_else ex,merge_else ey] at eq;exact goes_ne go eq
  · intro p x he
    have e:=merge_hits_other (ownSafe_ne i j l p).2.2 he.symm
    exact e.symm ▸ ownSafe_allowed i j l p
  · intro x t e;exact (merge_no ij x e).elim
  · intro p t;exact (ownSafe_ne i j l p).1
theorem weighted_hits (i j c:C n)(u:C n→ℝ):
    (∑x,if merge i j x=c then u x else 0)=u c+(if j=c then u i else 0)-(if i=c then u i else 0):=by
  classical
  have e:=sum_delta i (fun x=>if merge i j x=c then u x else 0) (fun x=>if x=c then u x else 0)
    (by intro x ne;simp[merge,ne])
  simp[merge] at e
  change (∑x,if merge i j x=c then u x else 0)-u c=_ at e
  linarith
theorem corner_row (f:Arr (X n) (Y n))(i j:C n):
    corner f (merge i j) id=diag f-fAA f i i+fAA f i j:=by
  classical
  unfold corner diag
  have q(x:C n):(∑y,if merge i j x=id y then fAA f x y else 0)=fAA f x (merge i j x):=by simp
  simp only[q]
  have e:=sum_delta i (fun x=>fAA f x (merge i j x)) (fun x=>fAA f x x)
    (by intro x ne;simp[merge,ne])
  simp[merge] at e
  change (∑x,fAA f x (merge i j x))-(∑x,fAA f x x)=_ at e
  linarith
theorem corner_col_delta (f:Arr (X n) (Y n))(a:C n→C n)(i j:C n):
    corner f a (merge i j)-corner f a id=
      (∑x,if a x=j then fAA f x i else 0)-(∑x,if a x=i then fAA f x i else 0):=by
  classical
  unfold corner
  rw[Finset.sum_comm (f:=fun x y=>if a x=merge i j y then fAA f x y else 0)]
  rw[Finset.sum_comm (f:=fun x y=>if a x=id y then fAA f x y else 0)]
  have h:=sum_delta i (fun y=>∑x,if a x=merge i j y then fAA f x y else 0)
    (fun y=>∑x,if a x=id y then fAA f x y else 0)
    (by intro y ne;simp[merge,ne])
  simpa[merge] using h
theorem corner_col (f:Arr (X n) (Y n))(i j:C n):
    corner f id (merge i j)=diag f-fAA f i i+fAA f j i:=by
  have h:=corner_col_delta f id i j
  rw[id_corner] at h
  simp at h
  linarith
theorem corner_merged (f:Arr (X n) (Y n))(i j:C n)(ne:i≠j):
    corner f (merge i j) (merge i j)=diag f+fAA f i j+fAA f j i:=by
  have h:=corner_col_delta f (merge i j) i j
  rw[corner_row,weighted_hits,weighted_hits] at h
  simp[ne,ne.symm] at h
  linarith
theorem corner_double (f:Arr (X n) (Y n))(i j l:C n)(ij:i≠j)(il:i≠l)(jl:j≠l):
    corner f (merge i j) (merge i l)=diag f-fAA f i i+fAA f i j+fAA f l i:=by
  have h:=corner_col_delta f (merge i j) i l
  rw[corner_row,weighted_hits,weighted_hits] at h
  simp[ij,ij.symm,il,jl] at h
  linarith
#print axioms splitBoth_tight
#print axioms corner_double
end
end ExcessSharp
