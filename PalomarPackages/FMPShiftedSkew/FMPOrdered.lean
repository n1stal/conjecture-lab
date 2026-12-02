module
public import FMPExterior
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
@[expose] public section
namespace FMPExterior
open scoped BigOperators
variable {R:Type*} [Ring R]

theorem orderedCoeff_append (xs ys:List R) (q:ℕ) :
    orderedCoeff (xs++ys) q =
      ∑ i∈Finset.range (q+1),orderedCoeff xs i*orderedCoeff ys (q-i) := by
  induction xs generalizing q with
  | nil =>
    rw [List.nil_append]
    have h0:0∈Finset.range (q+1):=by simp
    rw [Finset.sum_eq_single 0]
    · simp [orderedCoeff_zero]
    · intro i hi hne
      obtain ⟨j,rfl⟩ : ∃ j,i=j+1:=⟨i-1,by omega⟩
      rw [orderedCoeff_nil_succ,zero_mul]
    · intro h; exact (h h0).elim
  | cons x xs ih =>
    cases q with
    | zero => simp [orderedCoeff_zero]
    | succ q =>
      rw [List.cons_append,orderedCoeff_cons_succ,ih (q+1),ih q]
      rw [Finset.sum_range_succ' (f:=fun i=>orderedCoeff (x::xs) i*orderedCoeff ys (q+1-i))]
      rw [Finset.sum_range_succ' (f:=fun i=>orderedCoeff xs i*orderedCoeff ys (q+1-i))]
      simp only [orderedCoeff_zero,one_mul,Nat.sub_zero,orderedCoeff_cons_succ]
      have he : ∀ i:ℕ,q+1-(i+1)=q-i := by omega
      simp only [he,add_mul]
      rw [Finset.sum_add_distrib]
      have hm : (∑ i∈Finset.range (q+1), x*orderedCoeff xs i*orderedCoeff ys (q-i)) =
          x*(∑ i∈Finset.range (q+1),orderedCoeff xs i*orderedCoeff ys (q-i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc]
      rw [hm]
      abel

theorem orderedCoeff_over_length (xs:List R) (q:ℕ) (hq:xs.length<q) :
    orderedCoeff xs q=0 := by
  induction xs generalizing q with
  | nil =>
    have hpos:0<q:=by simpa using hq
    obtain ⟨j,rfl⟩ : ∃ j,q=j+1:=⟨q-1,by omega⟩
    exact orderedCoeff_nil_succ _
  | cons x xs ih =>
    have hlen:xs.length+1<q:=by simpa using hq
    obtain ⟨j,rfl⟩ : ∃ j,q=j+1:=⟨q-1,by omega⟩
    rw [orderedCoeff_cons_succ,ih (j+1) (by omega),ih j (by omega),mul_zero,add_zero]

/-- Ordered subsequences of specified length; multiplicities are by index. -/
def chooseColumns {V:Type*} (xs:List V) : ℕ→List (List V)
  | 0 => [[]]
  | k+1 => match xs with
    | [] => []
    | x::ys => chooseColumns ys (k+1) ++ (chooseColumns ys k).map (x::·)
termination_by xs.length

theorem choose_zero {V:Type*} (xs:List V) : chooseColumns xs 0=[[]] := by rw [chooseColumns.eq_def]

theorem choose_nil {V:Type*} (k:ℕ) : chooseColumns ([]:List V) (k+1)=[] := by
  rw [chooseColumns.eq_def]

theorem choose_cons {V:Type*} (x:V) (xs:List V) (k:ℕ) :
    chooseColumns (x::xs) (k+1)=chooseColumns xs (k+1)++(chooseColumns xs k).map (x::·) := by
  rw [chooseColumns.eq_def]

theorem choose_length {V:Type*} {xs w:List V} {k:ℕ} (h:w∈chooseColumns xs k) : w.length=k := by
  induction xs generalizing k w with
  | nil =>
    cases k with
    | zero => rw [choose_zero] at h; simpa using h
    | succ k => rw [choose_nil] at h; simp at h
  | cons x xs ih =>
    cases k with
    | zero => rw [choose_zero] at h; simpa using h
    | succ k =>
      rw [choose_cons] at h
      rcases List.mem_append.mp h with h|h
      · exact ih h
      · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
        simp [ih hv]

theorem list_sum_left_mul (x:R) (ls:List R) : x*ls.sum=(ls.map (x*·)).sum := by
  induction ls with
  | nil => simp
  | cons y ls ih => simp [mul_add,ih]

theorem orderedCoeff_choose {V:Type*} (f:V→R) (xs:List V) (q:ℕ) :
    orderedCoeff (xs.map f) q = ((chooseColumns xs q).map (fun ws=>(ws.map f).prod)).sum := by
  induction xs generalizing q with
  | nil =>
    cases q with
    | zero => simp [orderedCoeff_zero,choose_zero]
    | succ q => simp [orderedCoeff_nil_succ,choose_nil]
  | cons x xs ih =>
    cases q with
    | zero => simp [orderedCoeff_zero,choose_zero]
    | succ q =>
      rw [List.map_cons,orderedCoeff_cons_succ,ih (q+1),ih q,choose_cons,List.map_append,List.sum_append]
      congr 1
      rw [list_sum_left_mul,List.map_map,List.map_map]
      rfl

#print axioms orderedCoeff_append
#print axioms orderedCoeff_choose
end FMPExterior
