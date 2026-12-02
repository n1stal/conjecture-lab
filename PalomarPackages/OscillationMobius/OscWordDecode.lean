module
public import OscWord
@[expose] public section
namespace Oscillation

theorem prefix_rank_lt (b:Block) (bs:List Block) {i:ℕ} (hi:i<b.size) :
    (decode (b::bs))[i]!<b.size := by
  rw [decode,getElem!_pos]
  · rw [List.getElem_append_left (by simpa [piece_length] using hi)]
    exact piece_mem_lt (List.getElem_mem _)
  · simp [piece_length,decode_length]; omega

theorem first_size_le {a b:Block} {as bs:List Block}
    (ha:a.Valid) (hb:b.Valid) (he:decode (a::as)=decode (b::bs)) : b.size≤a.size := by
  by_contra hn
  obtain ⟨i,hi,hcross⟩ := piece_cross (n:=b.size) (p:=b.phase) (k:=a.size) hb.2.1 ha.1 (by omega)
  have hp := prefix_rank_lt a as hi
  rw [he,decode,getElem!_pos] at hp
  · rw [List.getElem_append_left (by rw [piece_length]; omega)] at hp
    rw [←getElem!_pos (piece b.size b.phase) i (by rw [piece_length]; omega)] at hp
    omega
  · simp [piece_length,decode_length]; omega

theorem decode_injective {as bs:List Block}
    (ha:∀ a∈as,a.Valid) (hb:∀ b∈bs,b.Valid)
    (he:decode as=decode bs) : as=bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hpos := (hb b (by simp)).1
      have hlen := congrArg List.length he
      simp [decode_length,sizeSum] at hlen
      omega
  | cons a as ih =>
    cases bs with
    | nil =>
      have hpos := (ha a (by simp)).1
      have hlen := congrArg List.length he
      simp [decode_length,sizeSum] at hlen
      omega
    | cons b bs =>
      have hA:=ha a (by simp)
      have hB:=hb b (by simp)
      have hsize:a.size=b.size :=
        Nat.le_antisymm (first_size_le hB hA he.symm) (first_size_le hA hB he)
      have hhead := congrArg (List.take a.size) he
      simp only [decode] at hhead
      rw [List.take_left' (piece_length _ _),List.take_left' (by rw [piece_length,hsize])] at hhead
      have hab := piece_eq_phase hA hB hsize hhead
      subst b
      have htail := congrArg (List.drop a.size) he
      simp only [decode] at htail
      rw [List.drop_left' (piece_length _ _),List.drop_left' (piece_length _ _)] at htail
      have hinj : Function.Injective (fun x:ℕ=>x+a.size) := by intro x y h; dsimp at h; omega
      have ht := (List.map_injective_iff.mpr hinj) htail
      rw [ih (fun x hx=>ha x (by simp [hx])) (fun x hx=>hb x (by simp [hx])) ht]

theorem eraseIdx_map_aux {α β:Type*} (f:α→β) (l:List α) (i:ℕ) :
    (l.map f).eraseIdx i = (l.eraseIdx i).map f := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.eraseIdx,ih]

theorem delete_sum_left {p q:Perm} (hp:∀ x∈p,x<p.length)
    {i:ℕ} (hi:i<p.length) :
    delete (p++q.map (·+p.length)) i =
      delete p i ++ q.map (·+(p.length-1)) := by
  have hi' : i<(p++q.map (·+p.length)).length := by simp; omega
  have he : (p++q.map (·+p.length))[i]! = p[i]! := by
    rw [getElem!_pos (p++q.map (·+p.length)) i hi',List.getElem_append_left hi,getElem!_pos p i hi]
  have hm : p[i]!∈p := by rw [getElem!_pos p i hi]; exact List.getElem_mem _
  unfold delete
  rw [List.eraseIdx_append_of_lt_length hi,he,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change (if p[i]! < x+p.length then x+p.length-1 else x+p.length)= x+(p.length-1)
  have ht := hp _ hm
  rw [ite_eq_left (show p[i]!<x+p.length by omega)]
  omega

theorem delete_sum_right {p q:Perm} (hp:∀ x∈p,x<p.length)
    {i:ℕ} (hi:p.length≤i) (hi':i<p.length+q.length) :
    delete (p++q.map (·+p.length)) i =
      p ++ (delete q (i-p.length)).map (·+p.length) := by
  have hq : i-p.length<q.length := by omega
  have hi'' : i<(p++q.map (·+p.length)).length := by simpa using hi'
  have he : (p++q.map (·+p.length))[i]! = q[i-p.length]!+p.length := by
    rw [getElem!_pos (p++q.map (·+p.length)) i hi'',List.getElem_append_right hi,List.getElem_map,getElem!_pos q (i-p.length) hq]
  unfold delete
  rw [List.eraseIdx_append_of_length_le hi,he,eraseIdx_map_aux,List.map_append,List.map_map,List.map_map]
  congr 1
  · calc
      _ = p.map id := by
        apply List.map_congr_left
        intro x hx
        have hlt:=hp x hx
        change (if q[i-p.length]!+p.length < x then x-1 else x)=x
        rw [ite_eq_right (show ¬q[i-p.length]!+p.length<x by omega)]
      _ = p := List.map_id _
  · apply List.map_congr_left
    intro x _
    change (if q[i-p.length]!+p.length < x+p.length then x+p.length-1 else x+p.length)=
      (if q[i-p.length]!<x then x-1 else x)+p.length
    split_ifs <;> omega

#print axioms decode_injective
#print axioms delete_sum_left
#print axioms delete_sum_right
end Oscillation
