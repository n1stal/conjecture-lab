module
public import SmallIntervals
public import Mathlib.Algebra.Order.Ring.Abs
@[expose] public section
namespace SunAdjacent
open List
set_option linter.unusedSimpArgs false

def edgeTotal (f:ℕ→ℕ→ℤ):List ℕ→ℤ
  | a::b::l=>f a b+edgeTotal f (b::l)
  | _=>0

theorem edgeTotal_eq_score (l:List ℕ):edgeTotal (fun a b=>(a:ℤ)*b) l=score l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases l <;> simp [edgeTotal,score,ih]

theorem edgeTotal_split (f:ℕ→ℕ→ℤ)(l r:List ℕ)(x:ℕ):
    edgeTotal f (l++x::r)=edgeTotal f (l++[x])+edgeTotal f (x::r) := by
  induction l with
  | nil=>simp [edgeTotal]
  | cons a l ih=>
    cases l with
    | nil=>simp [edgeTotal]
    | cons b l=>
      change f a b+edgeTotal f ((b::l)++x::r)=f a b+edgeTotal f ((b::l)++[x])+edgeTotal f (x::r)
      rw [ih]; ring

theorem edgeTotal_mono (f g:ℕ→ℕ→ℤ)(l:List ℕ)(h:∀ a b, f a b≤g a b):
    edgeTotal f l≤edgeTotal g l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact add_le_add (h a b) ih

def distance (a b:ℕ):ℤ := |(a:ℤ)-b|
def defect (n a b:ℕ):ℤ := |(a:ℤ)+b-n|

theorem distance_lower (l:List ℕ)(a b:ℕ)(ha:l.head?=some a)(hb:l.getLast?=some b):
    distance a b≤edgeTotal distance l := by
  induction l generalizing a with
  | nil=>simp at ha
  | cons x l ih=>
    simp only [List.head?_cons,Option.some.injEq] at ha
    subst a
    cases l with
    | nil=>simp at hb; subst b; simp [distance,edgeTotal]
    | cons y l=>
      have h:=ih y rfl (by simpa using hb)
      change distance x b≤distance x y+edgeTotal distance (y::l)
      apply le_trans _ (add_le_add_right h _)
      unfold distance
      rw [show (x:ℤ)-b=((x:ℤ)-y)+((y:ℤ)-b) by ring]
      exact abs_add_le _ _

theorem defect_lower (n:ℕ)(l:List ℕ)(a b:ℕ)(ha:l.head?=some a)(hb:l.getLast?=some b):
    (if l.length%2=1 then distance a b else defect n a b)≤edgeTotal (defect n) l := by
  induction l generalizing a with
  | nil=>simp at ha
  | cons x l ih=>
    simp only [List.head?_cons,Option.some.injEq] at ha
    subst a
    cases l with
    | nil=>simp at hb; subst b; simp [distance,edgeTotal]
    | cons y l=>
      have h:=ih y rfl (by simpa using hb)
      change (if (x::y::l).length%2=1 then distance x b else defect n x b)≤
        defect n x y+edgeTotal (defect n) (y::l)
      apply le_trans _ (add_le_add_right h _)
      by_cases he:(y::l).length%2=1
      · have he':¬(x::y::l).length%2=1:=by simp at he ⊢; omega
        rw [ite_eq_left he,ite_eq_right he']
        unfold distance defect
        rw [show (x:ℤ)+b-n=((x:ℤ)+y-n)+(-((y:ℤ)-b)) by ring]
        simpa only [abs_neg] using abs_add_le ((x:ℤ)+y-n) (-((y:ℤ)-b))
      · have he':(x::y::l).length%2=1:=by simp at he ⊢; omega
        rw [ite_eq_right he,ite_eq_left he']
        unfold distance defect
        rw [show (x:ℤ)-b=((x:ℤ)+y-n)+(-((y:ℤ)+b-n)) by ring]
        simpa only [abs_neg] using abs_add_le ((x:ℤ)+y-n) (-((y:ℤ)+b-n))

theorem distance_cycle_lower (l:List ℕ)(n:ℕ)(hn:n∈l):
    2*(n:ℤ)≤edgeTotal distance (0::(l++[0])) := by
  obtain ⟨p,q,rfl,_⟩:=List.eq_append_cons_of_mem hn
  have hs:0::((p++n::q)++[0])=(0::p)++n::(q++[0]):=by simp [List.append_assoc]
  rw [hs,edgeTotal_split]
  have h1:=distance_lower ((0::p)++[n]) 0 n (by simp) (by simp [List.getLast?_cons])
  have h2:=distance_lower (n::(q++[0])) n 0 (by simp) (by simp [List.getLast?_cons])
  simp [distance,abs_neg] at h1 h2
  change (n:ℤ)≤edgeTotal distance ((0::p)++[n]) at h1
  omega

theorem defect_cycle_lower (l:List ℕ)(n:ℕ)(hc:l.length=n)(hn:n/2∈l):
    (n:ℤ)-(n%2:ℕ)≤edgeTotal (defect n) (0::(l++[0])) := by
  have hcore:=defect_lower n (0::(l++[0])) 0 0 (by simp) (by simp [List.getLast?_cons])
  by_cases hpar:n%2=0
  · have hp:¬(0::(l++[0])).length%2=1:=by simp [hc]; omega
    rw [ite_eq_right hp] at hcore
    simp [defect,abs_neg] at hcore
    push_cast [hpar]
    omega
  · obtain ⟨p,q,he,_⟩:=List.eq_append_cons_of_mem hn
    have hs:0::(l++[0])=(0::p)++(n/2)::(q++[0]):=by rw [he]; simp [List.append_assoc]
    rw [hs,edgeTotal_split]
    have h1:=defect_lower n ((0::p)++[n/2]) 0 (n/2) (by simp) (by simp [List.getLast?_cons])
    have h2:=defect_lower n ((n/2)::(q++[0])) (n/2) 0 (by simp) (by simp [List.getLast?_cons])
    have hhalf:(↑(n/2):ℤ)≤n:=by exact_mod_cast Nat.div_le_self n 2
    have h1' : (↑(n/2):ℤ)≤edgeTotal (defect n) ((0::p)++[n/2]) := by
      apply le_trans _ h1
      split
      · simp only [distance,Nat.cast_zero,zero_sub,sub_zero,abs_neg]
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
      · simp only [defect,Nat.cast_zero,zero_add,add_zero]
        rw [abs_of_nonpos (sub_nonpos.mpr hhalf)]
        omega
    have h2' : (↑(n/2):ℤ)≤edgeTotal (defect n) ((n/2)::(q++[0])) := by
      apply le_trans _ h2
      split
      · simp only [distance,Nat.cast_zero,zero_sub,sub_zero,abs_neg]
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
      · simp only [defect,Nat.cast_zero,zero_add,add_zero]
        rw [abs_of_nonpos (sub_nonpos.mpr hhalf)]
        omega
    omega

#print axioms defect_cycle_lower
#print axioms distance_cycle_lower
end SunAdjacent
