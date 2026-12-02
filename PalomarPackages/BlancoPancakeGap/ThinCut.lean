module

public import WordTrie
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.List.OfFn

@[expose] public section
namespace Pancake
variable {α β:Type*}
def cutLen (s:α→Bool) (j:ℕ) : List α→ℕ
| []=>0
| a::l=>if s a then if j=0 then 0 else (cutLen s (j-1) l)+1 else (cutLen s j l)+1

theorem cutLen_le (s:α→Bool) (j:ℕ) (l:List α):cutLen s j l≤l.length := by
  induction l generalizing j with
  | nil => simp[cutLen]
  | cons a l ih =>
    simp only [cutLen,List.length_cons]
    split_ifs <;> first | omega | have hh:=ih (j-1); omega | have hh:=ih j; omega

theorem cutLen_split (s:α→Bool) (j:ℕ) (a b:List α)
    (ha:(a.filter s).length=j)
    (hb:∀ x xs,b=x::xs→s x=true) :
    cutLen s j (a++b)=a.length := by
  induction a generalizing j with
  | nil =>
    simp at ha; subst j
    cases b with
    | nil=>rfl
    | cons x xs=>simp[cutLen,hb x xs rfl]
  | cons x xs ih=>
    simp only [List.cons_append,List.length_cons,List.filter_cons] at ha ⊢
    by_cases hx:s x=true
    · simp [hx] at ha
      have hj:j≠0:=by omega
      simp [cutLen,hx,hj,ih (j-1) (by omega)]
    · simp [hx] at ha
      simp [cutLen,hx,ih j ha]

theorem cutLen_take_filter (s:α→Bool) (j:ℕ) (l:List α):
    ((l.take (cutLen s j l)).filter s)=(l.filter s).take j := by
  induction l generalizing j with
  | nil=>simp[cutLen]
  | cons a l ih=>
    by_cases ha:s a=true
    · cases j with
      | zero=>simp[cutLen,ha]
      | succ j=>simp[cutLen,ha,ih]
    · simp[cutLen,ha,ih]

theorem cutLen_suffix (s:α→Bool) (j:ℕ) (l:List α) :
    ∀ a xs,l.drop (cutLen s j l)=a::xs→s a=true := by
  induction l generalizing j with
  | nil=>simp
  | cons a l ih=>
    by_cases ha:s a=true
    · cases j with
      | zero=>
        intro x xs h
        simp[cutLen,ha] at h
        simpa [←h.1] using ha
      | succ j=>simpa[cutLen,ha,] using ih j
    · simpa[cutLen,ha,] using ih j

theorem cutLen_filter_length (s:α→Bool) (j:ℕ) (l:List α)
    (h:j≤(l.filter s).length) :
    ((l.take (cutLen s j l)).filter s).length=j := by
  rw[cutLen_take_filter,List.length_take,Nat.min_eq_left h]

theorem cutLen_pos (s:α→Bool) (j:ℕ) (l:List α)
    (hj:0<j) (h:j≤(l.filter s).length):0<cutLen s j l := by
  have he:=cutLen_filter_length s j l h
  by_contra hn
  have hz:cutLen s j l=0:=by omega
  simp[hz] at he
  omega

theorem cutLen_inj (s:α→Bool) (l:List α) {i j:ℕ}
    (hi:i≤(l.filter s).length) (hj:j≤(l.filter s).length)
    (he:cutLen s i l=cutLen s j l):i=j := by
  rw[←cutLen_filter_length s i l hi,←cutLen_filter_length s j l hj,he]

def flipL (k:ℕ) (l:List α):List α:=(l.take k).reverse++l.drop k

theorem cutLen_invariant (s:α→Bool) (j:ℕ) (l:List α)
    (hj:j≤(l.filter s).length):
    cutLen s j (flipL (cutLen s j l) l)=cutLen s j l := by
  unfold flipL
  have ha:(((l.take (cutLen s j l)).reverse).filter s).length=j:=by
    rw[List.filter_reverse,List.length_reverse]
    exact cutLen_filter_length s j l hj
  rw[cutLen_split s j _ _ ha (cutLen_suffix s j l)]
  simp[Nat.min_eq_left (cutLen_le s j l)]

theorem filter_flipL (s:α→Bool) (j:ℕ) (l:List α)
    (hj:j≤(l.filter s).length):
    (flipL (cutLen s j l) l).filter s=flipL j (l.filter s) := by
  unfold flipL
  rw[List.filter_append,List.filter_reverse,cutLen_take_filter]
  congr 1
  have h: ((l.take (cutLen s j l)).filter s)++((l.drop (cutLen s j l)).filter s)=l.filter s:=by
    rw[←List.filter_append,List.take_append_drop]
  have he:=congrArg (List.drop j) h
  rw[cutLen_take_filter] at he
  rw[List.drop_append_of_le_length] at he
  · simp at he
    exact he
  · simp [Nat.min_eq_left hj]

theorem take_flipL (k m:ℕ) (l:List α) (hkm:k≤m):
    (flipL k l).take m=flipL k (l.take m) := by
  unfold flipL
  rw[List.take_append]
  simp [List.take_take,Nat.min_eq_left hkm]
  -- use length constraints
  by_cases hk:k≤l.length
  · simp [Nat.min_eq_left hk,List.take_of_length_le (by simpa [Nat.min_eq_left hk] using hkm : ((l.take k).reverse).length≤m)]
    have he:=List.take_drop (l:=l) (i:=m-k) (j:=k)
    simpa [show k+(m-k)=m by omega] using he
  · have hk':l.length≤k:=by omega
    have hm:l.length≤m:=by omega
    simp [List.take_of_length_le hk',List.take_of_length_le hm,List.drop_eq_nil_of_le hk',List.length_reverse,hm]
end Pancake
