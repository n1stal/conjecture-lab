module
public import SortBinary
@[expose] public section
namespace MassProduction
theorem runNet_untouched {n : ℕ} {α : Type*} [LinearOrder α] (N : Network n)
    (x : Fin n→α) (i:Fin n)
    (h : ∀ p∈N,i≠p.1 ∧ i≠p.2) : runNet N x i=x i := by
  induction N generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [runNet,ih]
    · exact comparator_other p x i (h p (by simp)).1 (h p (by simp)).2
    · intro q hq;exact h q (by simp [hq])

theorem runNet_pair {n : ℕ} {α : Type*} [LinearOrder α] (N : Network n)
    (x : Fin n→α) (p:Fin n×Fin n) (hm:p∈N) (hn:N.Nodup)
    (hsep : ∀ q∈N,q≠p→p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2) :
    runNet N x p.1=min (x p.1) (x p.2) ∧
    runNet N x p.2=max (x p.1) (x p.2) := by
  induction N generalizing x with
  | nil => simp at hm
  | cons q qs ih =>
    rw [List.nodup_cons] at hn
    by_cases hq:q=p
    · subst q
      rw [runNet]
      constructor
      · rw [runNet_untouched]
        · exact comparator_left p x
        · intro q hq
          have hh:=hsep q (by simp [hq]) (fun he=>hn.1 (he ▸ hq))
          exact ⟨hh.1,hh.2.1⟩
      · rw [runNet_untouched]
        · exact comparator_right p x
        · intro q hq
          have hh:=hsep q (by simp [hq]) (fun he=>hn.1 (he ▸ hq))
          exact ⟨hh.2.2.1,hh.2.2.2⟩
    · have hp:p∈qs := by simpa [List.mem_cons,Ne.symm hq] using hm
      rw [runNet]
      have hh:=ih (comparator q x) hp hn.2 (fun r hr => hsep r (by simp [hr]))
      have sep:=hsep q (by simp) hq
      rw [comparator_other q x p.1 sep.1 sep.2.1,comparator_other q x p.2 sep.2.2.1 sep.2.2.2] at hh
      exact hh

theorem cleanupPair_inj (n:ℕ) : Function.Injective (cleanupPair n) := by
  intro i j h
  have he:=congrArg (fun p:Fin (2*n)×Fin (2*n)=>p.1.val) h
  change 2*i.val+1=2*j.val+1 at he
  exact Fin.ext (by omega)

theorem cleanupPair_disj (n:ℕ) (i j:Fin (n-1)) (h:i≠j) :
    (cleanupPair n i).1 ≠ (cleanupPair n j).1 ∧
    (cleanupPair n i).1 ≠ (cleanupPair n j).2 ∧
    (cleanupPair n i).2 ≠ (cleanupPair n j).1 ∧
    (cleanupPair n i).2 ≠ (cleanupPair n j).2 := by
  have hval : i.val≠j.val := fun h'=>h (Fin.ext h')
  constructor
  · intro he;have hh:=congrArg Fin.val he;change 2*i.val+1=2*j.val+1 at hh;omega
  constructor
  · intro he;have hh:=congrArg Fin.val he;change 2*i.val+1=2*j.val+2 at hh;omega
  constructor
  · intro he;have hh:=congrArg Fin.val he;change 2*i.val+2=2*j.val+1 at hh;omega
  · intro he;have hh:=congrArg Fin.val he;change 2*i.val+2=2*j.val+2 at hh;omega

theorem cleanup_at {n:ℕ} {α : Type*} [LinearOrder α] (x:Fin (2*n)→α) (i:Fin (n-1)) :
    runNet (cleanupNet n) x (cleanupPair n i).1 = min (x (cleanupPair n i).1) (x (cleanupPair n i).2)
    ∧ runNet (cleanupNet n) x (cleanupPair n i).2 = max (x (cleanupPair n i).1) (x (cleanupPair n i).2) := by
  apply runNet_pair
  · simp [cleanupNet]
  · exact (List.nodup_finRange _).map (cleanupPair_inj n)
  · intro q hq hne
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hq
    subst q
    exact cleanupPair_disj n i j (fun he=>hne (by rw [he]))

theorem cleanup_first {n:ℕ} (hn:0<n) {α : Type*} [LinearOrder α] (x:Fin (2*n)→α) :
    runNet (cleanupNet n) x ⟨0,by omega⟩=x ⟨0,by omega⟩ := by
  apply runNet_untouched
  intro q hq
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hq
  constructor
  · intro he;have hh:=congrArg Fin.val he;change 0=2*i.val+1 at hh;omega
  · intro he;have hh:=congrArg Fin.val he;change 0=2*i.val+2 at hh;omega

theorem cleanup_last {n:ℕ} (hn:0<n) {α : Type*} [LinearOrder α] (x:Fin (2*n)→α) :
    runNet (cleanupNet n) x ⟨2*n-1,by omega⟩=x ⟨2*n-1,by omega⟩ := by
  apply runNet_untouched
  intro q hq
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hq
  constructor
  · intro he;have hh:=congrArg Fin.val he;change 2*n-1=2*i.val+1 at hh;omega
  · intro he;have hh:=congrArg Fin.val he;change 2*n-1=2*i.val+2 at hh;omega

theorem cleanup_bitCut {n:ℕ} (hn:0<n) (x:Fin (2*n)→Bool) {a b:ℕ}
    (ha:a≤n) (hb:b≤n) (hba:b≤a) (hab:a≤b+2)
    (he:bitCut (x ∘ evenIndex n) a) (ho:bitCut (x ∘ oddIndex n) b) :
    bitCut (runNet (cleanupNet n) x) (a+b) := by
  intro i
  by_cases h0:i.val=0
  · have hi:i=⟨0,by omega⟩ := Fin.ext h0
    rw [hi]
    rw [cleanup_first hn]
    have hh:=he ⟨0,hn⟩
    change x ⟨0,by omega⟩ = if 0<a then false else true at hh
    rw [hh]
    split <;> split <;> simp_all
  by_cases hlast:i.val=2*n-1
  · have hi:i=⟨2*n-1,by omega⟩ := Fin.ext hlast
    rw [hi]
    rw [cleanup_last hn]
    have hh:=ho ⟨n-1,by omega⟩
    have hi:oddIndex n ⟨n-1,by omega⟩=(⟨2*n-1,by omega⟩:Fin (2*n)) := Fin.ext (by simp [oddIndex];omega)
    change x (oddIndex n ⟨n-1,by omega⟩) = if n-1<b then false else true at hh
    rw [hi] at hh
    rw [hh]
    split <;> split <;> simp_all <;> omega
  by_cases hpar:i.val%2=0
  · let j:Fin (n-1):=⟨i.val/2-1,by omega⟩
    have hi:i=(cleanupPair n j).2:=Fin.ext (by simp [cleanupPair,j];omega)
    rw [hi,(cleanup_at x j).2]
    have hx:(cleanupPair n j).1=oddIndex n ⟨j.val,by omega⟩:=rfl
    have hy:(cleanupPair n j).2=evenIndex n ⟨j.val+1,by omega⟩:=Fin.ext (by simp [cleanupPair,evenIndex];omega)
    rw [hx,hy]
    have h1:=ho ⟨j.val,by omega⟩
    have h2:=he ⟨j.val+1,by omega⟩
    simp only [Function.comp_apply] at h1 h2
    rw [h1,h2]
    change max (if i.val/2-1<b then false else true) (if i.val/2-1+1<a then false else true) = if 2*(i.val/2-1)+2<a+b then false else true
    split <;> split <;> split <;> simp_all <;> omega
  · let j:Fin (n-1):=⟨i.val/2,by omega⟩
    have hi:i=(cleanupPair n j).1:=Fin.ext (by simp [cleanupPair,j];omega)
    rw [hi,(cleanup_at x j).1]
    have hx:(cleanupPair n j).1=oddIndex n ⟨j.val,by omega⟩:=rfl
    have hy:(cleanupPair n j).2=evenIndex n ⟨j.val+1,by omega⟩:=Fin.ext (by simp [cleanupPair,evenIndex];omega)
    rw [hx,hy]
    have h1:=ho ⟨j.val,by omega⟩
    have h2:=he ⟨j.val+1,by omega⟩
    simp only [Function.comp_apply] at h1 h2
    rw [h1,h2]
    change min (if i.val/2<b then false else true) (if i.val/2+1<a then false else true) = if 2*(i.val/2)+1<a+b then false else true
    split <;> split <;> split <;> simp_all <;> omega
end MassProduction
