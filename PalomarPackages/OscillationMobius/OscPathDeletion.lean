module
public import OscPath
public import Mathlib.Data.List.Basic
@[expose] public section
namespace Oscillation

theorem comp_bound {n a b : ℕ} (ha:a<n) (hb:b<n) (hne:a≠b) :
    comp a b<n-1 := by
  unfold comp; split_ifs <;> omega

theorem delete_at_path {n p j i:ℕ} (hp:p<2) (hj:j<n) (hi:i<n) (hne:i≠j) :
    (delete (piece n p) (key n p j))[comp (key n p j) (key n p i)]! =
      comp (key n ((p+1)%2) j) (key n ((p+1)%2) i) := by
  have hj' := key_lt (p:=p) hj
  have hi' := key_lt (p:=p) hi
  have hne' := key_ne hp hi hj hne
  have hcb := comp_bound hj' hi' (Ne.symm hne')
  have hlen : ((piece n p).eraseIdx (key n p j)).length=n-1 := by
    rw [List.length_eraseIdx]
    simp [piece_length, hj']
  have helem : (piece n p)[key n p j]! = key n ((p+1)%2) j := by
    rw [piece_at hj',key_inv hp hj]
  have helem' : (piece n p)[key n p i]! = key n ((p+1)%2) i := by
    rw [piece_at hi',key_inv hp hi]
  unfold delete
  rw [getElem!_pos]
  · rw [List.getElem_map]
    have hget : ((piece n p).eraseIdx (key n p j))[comp (key n p j) (key n p i)] =
        (piece n p)[key n p i]! := by
      by_cases hlt:key n p j < key n p i
      · have hc : comp (key n p j) (key n p i)=key n p i-1 := by simp [comp,hlt]
        rw [List.getElem_eraseIdx_of_ge (h':=by omega)]
        have he : comp (key n p j) (key n p i)+1=key n p i := by omega
        rw [getElem!_pos (piece n p) (key n p i) (by simpa [piece_length] using hi')]
        congr
      · have hc : comp (key n p j) (key n p i)=key n p i := by simp [comp,hlt]
        rw [List.getElem_eraseIdx_of_lt (h':=by omega)]
        rw [getElem!_pos (piece n p) (key n p i) (by simpa [piece_length] using hi')]
        congr
    rw [hget,helem,helem']
    rfl
  · simpa [hlen] using hcb

theorem piece_delete {n p j:ℕ} (hp:p<2) (hj:j<n) :
    delete (piece n p) (key n p j) =
      piece j p ++ (piece (n-j-1) ((p+j+1)%2)).map (·+j) := by
  have hlen : (delete (piece n p) (key n p j)).length=n-1 := by
    simp [delete,List.length_eraseIdx,piece_length,key_lt (p:=p) hj]
  apply List.ext_getElem
  · simp [hlen,piece_length]; omega
  intro t ht ht'
  have ht0 : t<n-1 := by simpa [hlen] using ht
  rw [← getElem!_pos (delete (piece n p) (key n p j)) t ht]
  by_cases hlt:t<j
  · let i := key j p t
    have hi : i<j := key_lt hlt
    have hin : i<n := by omega
    have hne : i≠j := by omega
    have hdel := delete_at_path hp hj hin hne
    rw [key_left hp hi hj,key_inv hp hlt] at hdel
    rw [key_left (by omega : (p+1)%2<2) hi hj] at hdel
    rw [hdel,List.getElem_append_left (by simpa [piece_length] using hlt)]
    rw [← getElem!_pos (piece j p) t (by simpa [piece_length] using hlt)]
    exact (piece_at hlt).symm
  · let q := (p+j+1)%2
    have hq : q<2 := by dsimp [q]; omega
    have ht1 : t-j < n-j-1 := by omega
    let s := key (n-j-1) q (t-j)
    let i := j+1+s
    have hs : s<n-j-1 := key_lt ht1
    have hi : i<n := by dsimp [i]; omega
    have hji : j<i := by dsimp [i]; omega
    have hne : i≠j := by omega
    have hdel := delete_at_path hp hj hi hne
    have hsub : i-j-1=s := by dsimp [i]; omega
    rw [key_right hp hji hi,hsub] at hdel
    change (delete (piece n p) (key n p j))[j+key (n-j-1) q s]! = _ at hdel
    have he : j+key (n-j-1) q s=t := by
      dsimp [s]
      rw [key_inv hq ht1]
      omega
    rw [he,key_right (by omega : (p+1)%2<2) hji hi,hsub] at hdel
    have hphase : ((p+1)%2+j+1)%2=(q+1)%2 := by dsimp [q]; omega
    rw [hphase] at hdel
    rw [hdel,List.getElem_append_right (by simpa [piece_length] using Nat.le_of_not_gt hlt)]
    rw [List.getElem_map]
    simp only [piece_length]
    rw [← getElem!_pos (piece (n-j-1) q) (t-j) (by simpa [piece_length] using ht1)]
    rw [piece_at ht1]
    dsimp [s]
    omega

#print axioms piece_delete
end Oscillation
