module
public import SortCleanup
@[expose] public section
namespace MassProduction

theorem halfCut_even {n N:ℕ} (hN:2*n=N) {x:Fin (2*N)→Bool} {a b:ℕ}
    (h:halfCut x a b) :
    halfCut (x ∘ evenIndex N ∘ castIndex hN) ((a+1)/2) ((b+1)/2) := by
  constructor
  · intro i
    have hx:=h.1 (⟨2*i.val,by omega⟩:Fin N)
    change x (leftIndex N ⟨2*i.val,by omega⟩) = if 2*i.val<a then false else true at hx
    have he:evenIndex N (castIndex hN (leftIndex n i)) = leftIndex N ⟨2*i.val,by omega⟩ := rfl
    change x (evenIndex N (castIndex hN (leftIndex n i))) = _
    rw [he,hx]
    split <;> split <;> simp_all <;> omega
  · intro i
    have hx:=h.2 (⟨2*i.val,by omega⟩:Fin N)
    change x (rightIndex N ⟨2*i.val,by omega⟩) = if 2*i.val<b then false else true at hx
    have he:evenIndex N (castIndex hN (rightIndex n i)) = rightIndex N ⟨2*i.val,by omega⟩ := Fin.ext (by
      change 2*(n+i.val)=N+2*i.val;omega)
    change x (evenIndex N (castIndex hN (rightIndex n i))) = _
    rw [he,hx]
    split <;> split <;> simp_all <;> omega

theorem halfCut_odd {n N:ℕ} (hN:2*n=N) {x:Fin (2*N)→Bool} {a b:ℕ}
    (h:halfCut x a b) :
    halfCut (x ∘ oddIndex N ∘ castIndex hN) (a/2) (b/2) := by
  constructor
  · intro i
    have hx:=h.1 (⟨2*i.val+1,by omega⟩:Fin N)
    change x (leftIndex N ⟨2*i.val+1,by omega⟩) = if 2*i.val+1<a then false else true at hx
    have he:oddIndex N (castIndex hN (leftIndex n i)) = leftIndex N ⟨2*i.val+1,by omega⟩ := rfl
    change x (oddIndex N (castIndex hN (leftIndex n i))) = _
    rw [he,hx]
    split <;> split <;> simp_all <;> omega
  · intro i
    have hx:=h.2 (⟨2*i.val+1,by omega⟩:Fin N)
    change x (rightIndex N ⟨2*i.val+1,by omega⟩) = if 2*i.val+1<b then false else true at hx
    have he:oddIndex N (castIndex hN (rightIndex n i)) = rightIndex N ⟨2*i.val+1,by omega⟩ := Fin.ext (by
      change 2*(n+i.val)+1=N+(2*i.val+1);omega)
    change x (oddIndex N (castIndex hN (rightIndex n i))) = _
    rw [he,hx]
    split <;> split <;> simp_all <;> omega

theorem merge_binary (k:ℕ) (x:Fin (2*2^k)→Bool)
    (hl:Monotone (x ∘ leftIndex (2^k))) (hr:Monotone (x ∘ rightIndex (2^k))) :
    Monotone (runNet (mergeNet k) x) := by
  induction k with
  | zero =>
    change Monotone (comparator (0,1) x)
    intro i j hij
    have h0 : ∀ a:Fin (2*2^0), a=0 ∨ a=1 := by
      intro a
      have ha:a.val<2:=a.isLt
      by_cases h:a.val=0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by change a.val=1;omega))
    rcases h0 i with rfl|rfl <;> rcases h0 j with rfl|rfl
    · exact le_rfl
    · rw [comparator_left,comparator_right]; exact inf_le_sup
    · exfalso;exact (by decide : ¬ ((1:Fin (2*2^0))≤0)) hij
    · exact le_rfl
  | succ k ih =>
    let n := 2^k
    let N := 2^(k+1)
    have hn:0<n := Nat.pow_pos (by decide)
    have hN:2*n=N := by dsimp [n,N];rw [pow_succ];omega
    let fE : Fin (2*n)→Fin (2*N) := evenIndex N ∘ castIndex hN
    let fO : Fin (2*n)→Fin (2*N) := oddIndex N ∘ castIndex hN
    have hEf : Function.Injective fE := (even_inj N).comp (castIndex_inj hN)
    have hOf : Function.Injective fO := (odd_inj N).comp (castIndex_inj hN)
    obtain ⟨a,ha,b,hb,hcut⟩:=mono_halfCut x hl hr
    have hce : halfCut (x ∘ fE) ((a+1)/2) ((b+1)/2) := halfCut_even hN hcut
    have hco : halfCut (x ∘ fO) (a/2) (b/2) := halfCut_odd hN hcut
    have heM:=ih (x ∘ fE) (bitCut_mono hce.1) (bitCut_mono hce.2)
    have hoM:=ih (x ∘ fO) (bitCut_mono hco.1) (bitCut_mono hco.2)
    have heC:=bitCut_run_of_mono (mergeNet k) (x ∘ fE) heM
    have hoC:=bitCut_run_of_mono (mergeNet k) (x ∘ fO) hoM
    rw [halfCut_count (by omega) (by omega) hce] at heC
    rw [halfCut_count (by omega) (by omega) hco] at hoC
    let y := runNet (liftNet fE (mergeNet k)) x
    let z := runNet (liftNet fO (mergeNet k)) y
    have hyE : y ∘ fE = runNet (mergeNet k) (x ∘ fE) := runNet_lift fE hEf _ _
    have hyO : y ∘ fO = x ∘ fO := by
      funext i
      apply runNet_lift_other
      rintro ⟨j,hj⟩
      exact odd_not_even N (castIndex hN i) ⟨castIndex hN j,hj⟩
    have hzE : z ∘ fE = y ∘ fE := by
      funext i
      apply runNet_lift_other
      rintro ⟨j,hj⟩
      exact even_not_odd N (castIndex hN i) ⟨castIndex hN j,hj⟩
    have hzO : z ∘ fO = runNet (mergeNet k) (y ∘ fO) := runNet_lift fO hOf _ _
    rw [hyE] at hzE
    rw [hyO] at hzO
    have he : bitCut (z ∘ evenIndex N) ((a+1)/2+(b+1)/2) := by
      intro i
      let j : Fin (2*n) := castIndex hN.symm i
      have hh:=heC j
      rw [← hzE] at hh
      exact hh
    have ho : bitCut (z ∘ oddIndex N) (a/2+b/2) := by
      intro i
      let j : Fin (2*n) := castIndex hN.symm i
      have hh:=hoC j
      rw [← hzO] at hh
      exact hh
    have H:=cleanup_bitCut (n:=N) (by omega) z (by omega) (by omega) (by omega) (by omega) he ho
    change Monotone (runNet (liftNet fE (mergeNet k) ++ liftNet fO (mergeNet k) ++ cleanupNet N) x)
    rw [runNet_append,runNet_append]
    exact bitCut_mono H
end MassProduction
