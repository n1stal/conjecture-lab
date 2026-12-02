module
public import CBLCount
@[expose] public section
open Finset
namespace CBL

def block (M:ℕ) : List ℕ := (List.range M).reverse.map (fun j=>M+j)

theorem mem_block (M a:ℕ) : a∈block M ↔ M≤a ∧ a<2*M := by
  unfold block
  simp only [List.mem_map,List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨a-M,by omega,by omega⟩

theorem block_length (M:ℕ) : (block M).length=M := by simp [block]

theorem part_above_append (B W:List ℕ) (n:ℤ) (hB:∀ a∈B,0<a ∧ n<a) :
    part (B++W) n = part W n := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    have ha := hB a (by simp)
    rw [List.cons_append,part_small _ _ _ ha.1 ha.2]
    exact ih (fun b hb=>hB b (by simp [hb]))

theorem part_block_list (B W:List ℕ) (M:ℕ) (n:ℤ)
    (hM:0<M) (hB:∀ a∈B,M≤a) (hn:n<2*(M:ℤ)) :
    part (B++W) n = part W n+(B.map (fun (a:ℕ)=>part W (n-(a:ℤ)))).sum := by
  induction B with
  | nil => simp
  | cons a B ih =>
    have haM : M≤a:=hB a (by simp)
    have ha : 0<a:=by omega
    have ht : ∀ b∈B,M≤b:=fun b hb=>hB b (by simp [hb])
    rw [List.cons_append,List.map_cons,List.sum_cons,add_comm (part W (n-a)),←add_assoc,←ih ht]
    by_cases hn' : n<a
    · rw [part_small _ _ _ ha hn',part_neg W (by omega : n-(a:ℤ)<0)]
      ring
    · have hn0:0≤n:=by omega
      have hdiv:n.toNat/a=1:=by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [part_cons _ _ _ hn0,hdiv]
      norm_num [sum_range_succ]
      rw [part_above_append B W (n-a) (fun b hb=>⟨by have:=ht b hb; omega,by have:=ht b hb; omega⟩)]

theorem block_identity (W:List ℕ) (M:ℕ) (n:ℤ) (hM:0<M) (hn:n<2*(M:ℤ)) :
    part (block M++W) n = part W n + part (1::W) (n-M) := by
  rw [part_block_list _ _ _ _ hM (fun a ha=>(mem_block M a).mp ha |>.1) hn]
  congr 1
  unfold block
  rw [List.map_map,List.map_reverse,List.sum_reverse]
  have hs (f:ℕ→ℤ) (m:ℕ) : ((List.range m).map f).sum=∑ j∈Finset.range m,f j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
      simp
  rw [hs]
  simp only [Function.comp_apply]
  by_cases hn' : n-(M:ℤ)<0
  · rw [part_neg _ hn']
    apply Finset.sum_eq_zero
    intro j hj
    apply part_neg W
    push_cast
    omega
  · rw [part_cons _ _ _ (by omega),Nat.div_one]
    have hN:(n-(M:ℤ)).toNat+1≤M := by omega
    rw [←Finset.sum_range_add_sum_Ico _ hN]
    have hzero : (∑ j∈Finset.Ico ((n-(M:ℤ)).toNat+1) M, part W (n-(↑(M+j):ℤ)))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have h:=Finset.mem_Ico.mp hj
      apply part_neg W
      push_cast
      omega
    rw [hzero,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    push_cast
    ring

#print axioms block_identity
end CBL
