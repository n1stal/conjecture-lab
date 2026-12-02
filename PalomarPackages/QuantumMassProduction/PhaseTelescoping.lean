module
public import SentinelRanks
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section
namespace MassProduction
variable {G:Type*} [CommGroup G]

def phaseRatio {n:ℕ} (f:Fin (n+1)→G) (i:Fin n) : G :=
  f i.castSucc / f i.succ

theorem phase_one {n:ℕ} (f:Fin (n+1)→G) (v:Fin (n+1)) :
    f v = f (Fin.last n) * ∏ i:Fin n, if v<i.succ then phaseRatio f i else 1 := by
  classical
  let F : ℕ→G := fun k=>if h:k<n+1 then f ⟨k,h⟩ else 1
  have hF (i:Fin (n+1)) : F i.val=f i := by unfold F;rw [dite_eq_left i.isLt]
  have hp : ∏ i:Fin n, (if v<i.succ then phaseRatio f i else 1) =
      ∏ i∈Finset.Ico v.val n, F i/F (i+1) := by
    rw [← Finset.prod_filter]
    apply Finset.prod_bij (fun i _ => i.val)
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Ico]
      exact ⟨by have hh:=hi.2;change v.val<i.val+1 at hh;omega,i.isLt⟩
    · intro i hi j hj h
      exact Fin.ext h
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨⟨j,hj.2⟩,?_,rfl⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change v.val<j+1
      omega
    · intro i hi
      unfold phaseRatio
      rw [← hF i.castSucc,← hF i.succ]
      rfl
  rw [hp]
  have h := Finset.prod_Ico_div (f:=F) (m:=v.val) (n:=n) (show v.val≤n by have :=v.isLt;omega)
  have ht : (∏ i∈Finset.Ico v.val n,F i/F (i+1))=F v.val/F n := by
    rw [← inv_inj,← Finset.prod_inv_distrib]
    simpa [inv_div] using h
  rw [ht,hF v,show F n=f (Fin.last n) from hF (Fin.last n)]
  rw [mul_comm,div_mul_cancel]

theorem phase_batch {n:ℕ} (f:Fin (n+1)→G) (x:Fin (n+1)→Fin (n+1)) :
    (∏ i:Fin (n+1),f (x i)) =
      f (Fin.last n)^(n+1) * ∏ j:Fin n,(phaseRatio f j)^belowCount x j.succ := by
  classical
  calc
    _ = ∏ i:Fin (n+1), (f (Fin.last n) * ∏ j:Fin n, if x i<j.succ then phaseRatio f j else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      exact phase_one f (x i)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [← Finset.prod_filter,Finset.prod_const]
      rfl

def phaseConstant {n:ℕ} (f:Fin (n+1)→G) : G :=
  f (Fin.last n)^(n+1) / ∏ j:Fin n,(phaseRatio f j)^j.succ.val

theorem phase_sorted_ranks {n:ℕ} (f:Fin (n+1)→G) (x:Fin (n+1)→Fin (n+1))
    (σ:Equiv.Perm (Fin (2*(n+1)))) (hs:Monotone (keys x ∘ σ)) :
    (∏ i:Fin (n+1),f (x i)) =
      phaseConstant f * ∏ j:Fin n,(phaseRatio f j)^(σ.symm (leftIndex (n+1) j.succ)).val := by
  classical
  rw [phase_batch,phaseConstant]
  have hh : (∏ j:Fin n, phaseRatio f j ^ (σ.symm (leftIndex (n+1) j.succ)).val) =
    (∏ j:Fin n, phaseRatio f j ^ j.succ.val) *
    (∏ j:Fin n, phaseRatio f j ^ belowCount x j.succ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [sentinel_rank x σ hs,pow_add]
  rw [hh]
  rw [← mul_assoc,div_mul_cancel]

#print axioms phase_sorted_ranks
end MassProduction
