module
public import Path
@[expose] public section
namespace SunAdjacent
open List
set_option linter.unusedSimpArgs false

theorem perm_sum {l l':List ℕ}(h:l.Perm l'):l.sum=l'.sum := by
  induction h with
  | nil=>rfl
  | cons a h ih=>simp [ih]
  | swap a b l=>simp; omega
  | trans _ _ h1 h2=>exact h1.trans h2

theorem twice_range_sum (n:ℕ):2*((List.range' 1 n).sum:ℤ)=(n:ℤ)*(n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range'_concat,List.sum_append]
    simp only [List.sum_cons,List.sum_nil,add_zero,one_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ = 2*((List.range' 1 n).sum:ℤ)+2*(n+1) := by ring
      _ = _ := by rw [ih]; ring

theorem mem_range_one {n x:ℕ}:x∈List.range' 1 n ↔ 1≤x∧x≤n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i,hi,rfl⟩; simp; omega
  · intro hx; refine ⟨x-1,by omega,by simp; omega⟩

theorem complement_perm (n:ℕ)(l:List ℕ)(hp:l.Perm (List.range' 1 n)):
    (l.map (fun x=>n+1-x)).Perm (List.range' 1 n) := by
  have hbound (x:ℕ):x∈l↔1≤x∧x≤n := hp.mem_iff.trans mem_range_one
  have hn:l.Nodup := hp.nodup_iff.mpr List.nodup_range'
  have hmap:(l.map (fun x=>n+1-x)).Nodup:=List.Nodup.map_on
    (fun x hx y hy h=>by have :=(hbound x).mp hx; have :=(hbound y).mp hy; omega) hn
  apply (List.perm_ext_iff_of_nodup hmap List.nodup_range').mpr
  intro x
  rw [List.mem_map,mem_range_one]
  constructor
  · rintro ⟨y,hy,rfl⟩; have :=(hbound y).mp hy; omega
  · intro hx; refine ⟨n+1-x,(hbound _).mpr (by omega),by omega⟩

theorem complement_score (n:ℕ)(l:List ℕ)(a b:ℕ)
    (ha:l.head?=some a)(hb:l.getLast?=some b)(hbound:∀x∈l,x≤n):
    score (l.map (fun x=>n+1-x))=score l+((l.length:ℤ)-1)*(n+1)^2
      -(n+1)*(2*(l.sum:ℤ)-a-b) := by
  induction l generalizing a with
  | nil=>simp at ha
  | cons x l ih=>
    simp only [List.head?_cons,Option.some.injEq] at ha
    subst a
    cases l with
    | nil=>
      simp at hb; subst b
      simp only [List.map_cons,List.map_nil,score,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]; ring
    | cons y l=>
      have hx:=hbound x (by simp)
      have hy:=hbound y (by simp)
      have hh:(y::l).getLast?=some b:=by simpa using hb
      have hrest:∀z∈y::l,z≤n:=fun z hz=>hbound z (by simp [hz])
      have h:=ih y rfl hh hrest
      simp only [List.map_cons,score,List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one] at *
      rw [h]
      push_cast [Nat.cast_sub (show x≤n+1 by omega),Nat.cast_sub (show y≤n+1 by omega)]
      ring

theorem Path.complement {n:ℕ}{a b:ℕ}{s:ℤ}(h:Path n a b s):
    Path n (n+1-a) (n+1-b) (s+(n+1)*((a:ℤ)+b-(n+1))) := by
  obtain ⟨l,hp,ha,hb,hs⟩:=h
  refine ⟨l.map (fun x=>n+1-x),complement_perm n l hp,by simp [ha],by simp [hb],?_⟩
  have hbound:∀x∈l,x≤n:=fun x hx=>(mem_range_one.mp (hp.mem_iff.mp hx)).2
  have hlen:l.length=n:=by simpa using hp.length_eq
  have hsum:2*(l.sum:ℤ)=(n:ℤ)*(n+1):=by rw [perm_sum hp,twice_range_sum]
  rw [complement_score n l a b ha hb hbound,hs,hlen,hsum]
  ring

theorem Path.low_low {n:ℕ}{s:ℤ}(hn:2≤n)(h:Path n (n-1) n s):
    Path n 1 2 (s+(n+1)*((n:ℤ)-2)) := by
  convert (h.complement).reverse using 1
  · omega
  · omega
  · push_cast [Nat.cast_sub (show 1≤n by omega)]; ring

#print axioms Path.low_low
end SunAdjacent
