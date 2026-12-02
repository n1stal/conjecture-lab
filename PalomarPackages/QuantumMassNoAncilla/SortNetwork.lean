module
public import SortNetworkCore
public import Mathlib.Tactic.Ring
@[expose] public section
namespace MassProduction

def evenIndex (n : ℕ) (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def oddIndex (n : ℕ) (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩
def leftIndex (n : ℕ) (i : Fin n) : Fin (2*n) := ⟨i.val,by omega⟩
def rightIndex (n : ℕ) (i : Fin n) : Fin (2*n) := ⟨n+i.val,by omega⟩

theorem even_inj (n : ℕ) : Function.Injective (evenIndex n) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  change 2*i.val=2*j.val at this
  omega

theorem odd_inj (n : ℕ) : Function.Injective (oddIndex n) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  change 2*i.val+1=2*j.val+1 at this
  omega

theorem left_inj (n : ℕ) : Function.Injective (leftIndex n) := by
  intro i j h
  exact Fin.ext (congrArg (fun a:Fin (2*n)=>a.val) h)

theorem right_inj (n : ℕ) : Function.Injective (rightIndex n) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  change n+i.val=n+j.val at this
  omega

theorem odd_not_even (n : ℕ) (i : Fin n) : oddIndex n i ∉ Set.range (evenIndex n) := by
  rintro ⟨j,h⟩
  have := congrArg Fin.val h
  change 2*j.val=2*i.val+1 at this
  omega

theorem even_not_odd (n : ℕ) (i : Fin n) : evenIndex n i ∉ Set.range (oddIndex n) := by
  rintro ⟨j,h⟩
  have := congrArg Fin.val h
  change 2*j.val+1=2*i.val at this
  omega

theorem right_not_left (n : ℕ) (i : Fin n) : rightIndex n i ∉ Set.range (leftIndex n) := by
  rintro ⟨j,h⟩
  have := congrArg Fin.val h
  change j.val=n+i.val at this
  omega

theorem left_not_right (n : ℕ) (i : Fin n) : leftIndex n i ∉ Set.range (rightIndex n) := by
  rintro ⟨j,h⟩
  have := congrArg Fin.val h
  change n+j.val=i.val at this
  omega

def castIndex {n m : ℕ} (h:n=m) : Fin n→Fin m := Fin.cast h
theorem castIndex_inj {n m:ℕ} (h:n=m) : Function.Injective (castIndex h) := fun _ _ h' => Fin.ext (congrArg (fun a:Fin m=>a.val) h')

def cleanupPair (n : ℕ) (i : Fin (n-1)) : Fin (2*n) × Fin (2*n) :=
  (⟨2*i.val+1,by omega⟩,⟨2*i.val+2,by omega⟩)

def cleanupNet (n : ℕ) : Network (2*n) :=
  (List.finRange (n-1)).map (cleanupPair n)

/-- Odd-even merge of two sorted blocks, each of length 2^k. -/
def mergeNet : (k : ℕ) → Network (2*2^k)
  | 0 => [(0,1)]
  | k+1 =>
    let hn : 2*2^k = 2^(k+1) := by rw [pow_succ]; omega
    liftNet (fun i => evenIndex (2^(k+1)) (castIndex hn i)) (mergeNet k) ++
    liftNet (fun i => oddIndex (2^(k+1)) (castIndex hn i)) (mergeNet k) ++
    cleanupNet (2^(k+1))

/-- Batcher sorter on 2^k wires. -/
def sortNet : (k : ℕ) → Network (2^k)
  | 0 => []
  | k+1 =>
    let hn : 2*2^k=2^(k+1) := by rw [pow_succ];omega
    liftNet (fun i => castIndex hn (leftIndex (2^k) i)) (sortNet k) ++
    liftNet (fun i => castIndex hn (rightIndex (2^k) i)) (sortNet k) ++
    liftNet (castIndex hn) (mergeNet k)

theorem liftNet_length {n m : ℕ} (f : Fin n→Fin m) (N : Network n) :
    (liftNet f N).length=N.length := List.length_map _

theorem cleanup_length (n:ℕ) : (cleanupNet n).length=n-1 := by simp [cleanupNet]

theorem merge_length (k : ℕ) : (mergeNet k).length ≤ (k+1)*2^k := by
  induction k with
  | zero => simp [mergeNet]
  | succ k ih =>
    simp only [mergeNet,List.length_append,liftNet_length,cleanup_length,pow_succ]
    calc
      _ ≤ 2*((k+1)*2^k)+2^k*2 := by omega
      _ = _ := by ring

theorem sort_length (k : ℕ) : (sortNet k).length ≤ k*k*2^k := by
  induction k with
  | zero => simp [sortNet]
  | succ k ih =>
    simp only [sortNet,List.length_append,liftNet_length,pow_succ]
    have hm := merge_length k
    calc
      _ ≤ 2*(k*k*2^k)+(k+1)*2^k := by omega
      _ ≤ 2*(k*k*2^k)+ 2*((k+1)*2^k)+2*(k*2^k) := by omega
      _ = _ := by ring
end MassProduction
