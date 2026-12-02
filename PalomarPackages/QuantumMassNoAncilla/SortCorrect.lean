module
public import SortMerge
@[expose] public section
namespace MassProduction

theorem merge_sorted {α : Type*} [LinearOrder α] (k:ℕ) (x:Fin (2*2^k)→α)
    (hl:Monotone (x ∘ leftIndex (2^k))) (hr:Monotone (x ∘ rightIndex (2^k))) :
    Monotone (runNet (mergeNet k) x) := by
  intro i j hij
  by_contra! hji
  let y:=runNet (mergeNet k) x
  let f:α→Bool:=fun a=>decide (y j<a)
  have hf:Monotone f:=by
    intro a b hab
    by_cases h:y j<a
    · have h':y j<b:=lt_of_lt_of_le h hab
      simp [f,h,h']
    · simp [f,h]
  have hM:=merge_binary k (f ∘ x) (hf.comp hl) (hf.comp hr)
  rw [← runNet_map f hf] at hM
  have H:=hM hij
  have hi:f (y i)=true:=by simp [f,y,hji]
  have hj:f (y j)=false:=by simp [f]
  change f (y i)≤f (y j) at H
  rw [hi,hj] at H
  exact (by decide : ¬ true≤false) H

theorem sort_sorted {α:Type*} [LinearOrder α] (k:ℕ) (x:Fin (2^k)→α) :
    Monotone (runNet (sortNet k) x) := by
  induction k with
  | zero =>
    intro i j _
    have h:i=j:=Fin.ext (by have hi:i.val<1:=i.isLt;have hj:j.val<1:=j.isLt;omega)
    rw [h]
  | succ k ih =>
    let n:=2^k
    let N:=2^(k+1)
    have hN:2*n=N:=by dsimp [n,N];rw [pow_succ];omega
    let fL:Fin n→Fin N:=castIndex hN ∘ leftIndex n
    let fR:Fin n→Fin N:=castIndex hN ∘ rightIndex n
    let g:Fin (2*n)→Fin N:=castIndex hN
    have hfL:Function.Injective fL:=(castIndex_inj hN).comp (left_inj n)
    have hfR:Function.Injective fR:=(castIndex_inj hN).comp (right_inj n)
    let y:=runNet (liftNet fL (sortNet k)) x
    let z:=runNet (liftNet fR (sortNet k)) y
    have hyL:y ∘ fL=runNet (sortNet k) (x ∘ fL):=runNet_lift fL hfL _ _
    have hyR:y ∘ fR=x ∘ fR:=by
      funext i
      apply runNet_lift_other
      rintro ⟨j,hj⟩
      exact right_not_left n i ⟨j,castIndex_inj hN hj⟩
    have hzL:z ∘ fL=y ∘ fL:=by
      funext i
      apply runNet_lift_other
      rintro ⟨j,hj⟩
      exact left_not_right n i ⟨j,castIndex_inj hN hj⟩
    have hzR:z ∘ fR=runNet (sortNet k) (y ∘ fR):=runNet_lift fR hfR _ _
    rw [hyL] at hzL
    rw [hyR] at hzR
    have hLM:Monotone ((z ∘ g) ∘ leftIndex n):=by
      change Monotone (z ∘ fL)
      rw [hzL]
      exact ih _
    have hRM:Monotone ((z ∘ g) ∘ rightIndex n):=by
      change Monotone (z ∘ fR)
      rw [hzR]
      exact ih _
    have hm:=merge_sorted k (z ∘ g) hLM hRM
    change Monotone (runNet (liftNet fL (sortNet k) ++ liftNet fR (sortNet k) ++ liftNet g (mergeNet k)) x)
    rw [runNet_append,runNet_append]
    have he:=runNet_lift g (castIndex_inj hN) (mergeNet k) z
    rw [← he] at hm
    intro i j hij
    exact hm (show castIndex hN.symm i≤castIndex hN.symm j from hij)

theorem sort_network_exists (n:ℕ) :
    ∃ N:Network (2^n), N.length≤n*n*2^n ∧ ∀ {α:Type} [LinearOrder α] (x:Fin (2^n)→α),Monotone (runNet N x) :=
  ⟨sortNet n,sort_length n,fun x=>sort_sorted n x⟩

#print axioms sort_network_exists
end MassProduction
