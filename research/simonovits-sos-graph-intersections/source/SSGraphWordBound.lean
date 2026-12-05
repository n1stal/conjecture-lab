module
public import SSGraphLCP
public import SSGraphMonotone
public import SSGraphOrthoplex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- The shared ordered-differences bound. Only the off-diagonal Gram
is prescribed; diagonal values need not agree with the prefix formula. -/
theorem word_pair_bound {ι α β : Type} [Fintype ι] [Fintype α] [LinearOrder β]
    (x:ι→α→ℝ) (f g:ι→List β) (c:ℕ) (scale:ℝ) (hs:0≤scale)
    (hinj:Function.Injective x)
    (hGram:∀ i j,i≠j→
      (∑ a,x i a*x j a)=scale*quad c (lcp (f i) (f j)+lcp (g i) (g j))) :
    Fintype.card ι≤(4*Fintype.card α+1)^2 := by
  classical
  obtain ⟨t,ht,h,hhi,hf,hg⟩:=two_orders_subsequence f g
  let r:=t/2
  let a (j:Fin r):Fin t:=⟨2*j.val,by have hj:=j.isLt;dsimp [r] at hj;omega⟩
  let b (j:Fin r):Fin t:=⟨2*j.val+1,by have hj:=j.isLt;dsimp [r] at hj;omega⟩
  let y (j:Fin r) (z:α):ℝ:=x (h (b j)) z-x (h (a j)) z
  have hne : ∀ j,∃ z,y j z≠0 := by
    intro j
    by_contra hn
    push_neg at hn
    have he : x (h (b j))=x (h (a j)) := by
      funext z
      exact sub_eq_zero.mp (hn z)
    have hidx:=hhi (hinj he)
    have hval:=congrArg Fin.val hidx
    dsimp [a,b] at hval
    omega
  have hdots : ∀ j l:Fin r,j≠l→∑ z,y j z*y l z≤0 := by
    suffices hlt : ∀ j l:Fin r,j<l→∑ z,y j z*y l z≤0 by
      intro j l hne'
      rcases lt_or_gt_of_ne hne' with hjl|hlj
      · exact hlt j l hjl
      · simpa only [mul_comm] using hlt l j hlj
    intro j l hjl
    have hab : a j<b j := by change 2*j.val<2*j.val+1;omega
    have hbc : b j<a l := by change 2*j.val+1<2*l.val;omega
    have hcd : a l<b l := by change 2*l.val<2*l.val+1;omega
    have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    have had := hac.trans hcd
    have hneAC : h (a j)≠h (a l) := fun he=>hac.ne (hhi he)
    have hneBD : h (b j)≠h (b l) := fun he=>hbd.ne (hhi he)
    have hneAD : h (a j)≠h (b l) := fun he=>had.ne (hhi he)
    have hneBC : h (b j)≠h (a l) := fun he=>hbc.ne (hhi he)
    have hF : f (h (a j))≤f (h (b j)) ∧ f (h (b j))≤f (h (a l)) ∧
        f (h (a l))≤f (h (b l)) :=
      ⟨hf hab.le,hf hbc.le,hf hcd.le⟩
    have hG : (g (h (a j))≤g (h (b j)) ∧ g (h (b j))≤g (h (a l)) ∧
        g (h (a l))≤g (h (b l))) ∨
      (g (h (b l))≤g (h (a l)) ∧ g (h (a l))≤g (h (b j)) ∧
        g (h (b j))≤g (h (a j))) := by
      rcases hg with hm|hm
      · exact Or.inl ⟨hm hab.le,hm hbc.le,hm hcd.le⟩
      · exact Or.inr ⟨hm hcd.le,hm hbc.le,hm hab.le⟩
    have hquad:=two_lcp_quad c (Or.inl hF) hG
    have hsquad := mul_le_mul_of_nonneg_left hquad hs
    have heq : (∑ z,y j z*y l z) =
        (∑ z,x (h (a j)) z*x (h (a l)) z)+
        (∑ z,x (h (b j)) z*x (h (b l)) z)-
        (∑ z,x (h (a j)) z*x (h (b l)) z)-
        (∑ z,x (h (b j)) z*x (h (a l)) z) := by
      simp only [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      apply sum_congr rfl
      intro z _
      dsimp [y]
      ring
    rw [heq,hGram _ _ hneAC,hGram _ _ hneBD,hGram _ _ hneAD,hGram _ _ hneBC]
    linarith only [hsquad]
  have hr:=nonpositive_vectors_bound y hne hdots
  have hr' : t/2≤2*Fintype.card α := by simpa [r] using hr
  have htb : t≤4*Fintype.card α+1 := by omega
  exact ht.trans (by
    simpa only [pow_two] using Nat.mul_le_mul htb htb)

end SSGraphIntersections
