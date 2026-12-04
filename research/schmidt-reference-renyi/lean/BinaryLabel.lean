module
public import WalshFinite
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Ring.GeomSum

/-! Integer Walsh moments are optimized by standard binary-order sorting. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

/-- The ordinary integer binary label, coordinate zero least significant. -/
def label {n}(x:H n):ℤ:=∑i:Fin n,if x i=0 then 0 else (2:ℤ)^i.val

def sortedCB {n}(f:H n→ℝ):Prop:=∀ x y,label x≤label y→f y≤f x

def sortingCost {n}(f:H n→ℝ):ℝ:=∑x:H n,(label x:ℝ)*f x

lemma low_weights {n}(i:Fin n):
    (∑ j∈Finset.univ.filter (fun j:Fin n=>j < i),(2:ℤ)^j.val)=(2:ℤ)^i.val-1:=by
  classical
  have he:(∑j∈Finset.univ.filter (fun j:Fin n=>j < i),(2:ℤ)^j.val)=
      ∑k∈Finset.range i.val,(2:ℤ)^k:=by
    apply Finset.sum_bij (fun j _=>j.val)
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j hj k hk h
      exact Fin.ext h
    · intro k hk
      have hki:=Finset.mem_range.mp hk
      exact ⟨⟨k,hki.trans i.isLt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hki⟩,rfl⟩
    · intros; rfl
  rw[he]
  generalize i.val=k
  induction k with
  | zero=>simp
  | succ k ih=>rw[Finset.sum_range_succ,ih,pow_succ]; ring

lemma label_highest_lt {n}(x y:H n)(i:Fin n)(hx:x i=0)(hy:y i=1)
    (higher:∀ j:Fin n,i < j→x j=y j):label x<label y:=by
  classical
  let t: H n→Fin n→ℤ:=fun z j=>if z j=0 then 0 else 2^j.val
  have hlow:(∑j∈Finset.univ.erase i, -(if j < i then (2:ℤ)^j.val else 0))=
      1-(2:ℤ)^i.val:=by
    rw[Finset.sum_neg_distrib]
    have he:(∑j∈Finset.univ.erase i,if j < i then (2:ℤ)^j.val else 0)=
        ∑j∈Finset.univ.filter (fun j:Fin n=>j < i),(2:ℤ)^j.val:=by
      rw[←Finset.sum_filter,Finset.filter_erase]
      congr 1
      ext j; simp
    rw[he,low_weights]
    ring
  have hpart:(∑j∈Finset.univ.erase i,-(if j < i then (2:ℤ)^j.val else 0))≤
      ∑j∈Finset.univ.erase i,(t y j-t x j):=by
    apply Finset.sum_le_sum
    intro j hj
    have hji: j≠i:=(Finset.mem_erase.mp hj).1
    by_cases h:j < i
    · have hpow:0≤(2:ℤ)^j.val:=by positivity
      simp only[ite_eq_left h,t]
      split <;> split <;> omega
    · have hij:i < j:=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hji)
      simp[ite_eq_right h,t,higher j hij]
  have hs:(∑j∈Finset.univ.erase i,(t y j-t x j))+(t y i-t x i)=label y-label x:=by
    rw[Finset.sum_erase_add _ _ (Finset.mem_univ i),Finset.sum_sub_distrib]
    rfl
  have hi:t y i-t x i=(2:ℤ)^i.val:=by simp[t,hx,hy]
  rw[hlow] at hpart
  omega

lemma largest_diff {n}(x y:H n)(hne:x≠y):
    ∃i:Fin n,x i≠y i ∧ ∀j:Fin n,i < j→x j=y j:=by
  classical
  let S:Finset (Fin n):=Finset.univ.filter (fun j=>x j≠y j)
  have hS:S.Nonempty:=by
    by_contra h
    apply hne
    funext j
    by_contra hj
    exact h ⟨j,by simp[S,hj]⟩
  let i:=S.max' hS
  refine ⟨i,(Finset.mem_filter.mp (Finset.max'_mem S hS)).2,?_⟩
  intro j hij
  by_contra hj
  exact (not_le_of_gt hij) (Finset.le_max' S j (by simp[S,hj]))

lemma label_injective {n}:Function.Injective (label (n:=n)):=by
  intro x y he
  by_contra hn
  obtain ⟨i,hd,hh⟩:=largest_diff x y hn
  rcases bit_cases (x i) with hx|hx <;> rcases bit_cases (y i) with hy|hy
  · exact hd (hx.trans hy.symm)
  · exact (ne_of_lt (label_highest_lt x y i hx hy hh)) he
  · exact (ne_of_lt (label_highest_lt y x i hy hx (fun j hj=>(hh j hj).symm))) he.symm
  · exact hd (hx.trans hy.symm)


#print axioms label_injective
end E27
end
