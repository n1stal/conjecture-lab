module
public import DKClassification
@[expose] public section
namespace DK
open Finset BigOperators
def recNat {n:ℕ} (x d:Fin n→ℕ) : Prop := ∀ i,d i=x i-d (prv i)
def Match {n:ℕ} (M:Finset (Fin n)) : Prop := ∀ i∈M,nxt i∉M
lemma match_prev {n:ℕ} {M:Finset (Fin n)} (hm:Match M) {i:Fin n}
    (hi:i∈M) : prv i∉M := by
  intro hp
  exact hm _ hp (by simpa using hi)
lemma recNat_cyclic {n:ℕ} (x d:Fin n→ℕ) : recNat x d ↔ cyclic (natLift x) (natLift d) := by
  constructor
  · intro h i
    have hd:=h i
    dsimp [natLift]
    by_cases hh:x i≤d (prv i)
    · have he:d i=0:=by omega
      have h':(x i:ℝ)≤d (prv i):=by exact_mod_cast hh
      rw [he,Nat.cast_zero,max_eq_left (by linarith)]
    · have he:d i+d (prv i)=x i:=by omega
      have h':(d i:ℝ)+d (prv i)=x i:=by exact_mod_cast he
      have hh':0≤(x i:ℝ)-d (prv i):=by have:=Nat.cast_nonneg (α:=ℝ) (d i);linarith
      rw [max_eq_right hh'];linarith
  · intro h i
    have hd:=h i
    dsimp [natLift] at hd
    by_cases hh:x i≤d (prv i)
    · have h':(x i:ℝ)≤d (prv i):=by exact_mod_cast hh
      rw [max_eq_left (by linarith)] at hd
      have hd':d i=0:=by exact_mod_cast hd
      omega
    · have h':(d (prv i):ℝ)≤x i:=by exact_mod_cast (show d (prv i)≤x i by omega)
      rw [max_eq_right (by linarith)] at hd
      have h':d i+d (prv i)=x i:=by exact_mod_cast (show (d i:ℝ)+d (prv i)=x i by linarith)
      omega
def marks {n:ℕ} (x d:Fin n→ℕ) : Finset (Fin n) :=
  univ.filter fun i=>d (nxt i)=0 ∧ 0<x (nxt i)
@[simp] lemma mem_marks {n:ℕ} (x d:Fin n→ℕ) (i:Fin n) :
    i∈marks x d ↔ d (nxt i)=0 ∧ 0<x (nxt i) := by simp [marks]
lemma marks_left_pos {n:ℕ} {x d:Fin n→ℕ} (hr:recNat x d) {i:Fin n}
    (hi:i∈marks x d) : 0<d i ∧ x (nxt i)≤d i := by
  have h:=hr (nxt i)
  rw [prv_nxt] at h
  rw [mem_marks] at hi
  omega
lemma marks_match {n:ℕ} {x d:Fin n→ℕ} (hr:recNat x d) : Match (marks x d) := by
  intro i hi hj
  have h:=(mem_marks x d i).mp hi
  have h':=marks_left_pos hr hj
  omega
def encode {n:ℕ} (x d:Fin n→ℕ) : Fin n→ℕ := fun i=>
  if i∈marks x d then x (nxt i)-1
  else if prv i∈marks x d then d (prv i)-x i
  else d i
def decodeD {n:ℕ} (M:Finset (Fin n)) (s:Fin n→ℕ) : Fin n→ℕ := fun i=>
  if i∈M then s i+s (nxt i)+1
  else if prv i∈M then 0
  else s i
def decodeX {n:ℕ} (M:Finset (Fin n)) (s:Fin n→ℕ) : Fin n→ℕ := fun i=>
  if prv i∈M then s (prv i)+1
  else if decodeD M s i=0 then 0
  else decodeD M s i+decodeD M s (prv i)
lemma decode_rec {n:ℕ} {M:Finset (Fin n)} (hm:Match M) (s:Fin n→ℕ) :
    recNat (decodeX M s) (decodeD M s) := by
  intro i
  by_cases hp:prv i∈M
  · have hi:i∉M:=by simpa using hm _ hp
    simp [decodeD,decodeX,hp,hi,nxt_prv]
  · by_cases hz:decodeD M s i=0
    · simp [decodeX,hp,hz]
    · simp [decodeX,hp,hz]
lemma decode_marks {n:ℕ} {M:Finset (Fin n)} (hm:Match M) (s:Fin n→ℕ) :
    marks (decodeX M s) (decodeD M s)=M := by
  ext i
  rw [mem_marks]
  by_cases hi:i∈M
  · have hn:=hm i hi
    simp [decodeD,decodeX,hn,hi,prv_nxt]
  · simp only [decodeX,prv_nxt,hi,ite_false]
    by_cases hz:decodeD M s (nxt i)=0 <;> simp [hz]
lemma encode_decode {n:ℕ} {M:Finset (Fin n)} (hm:Match M) (s:Fin n→ℕ) :
    encode (decodeX M s) (decodeD M s)=s := by
  funext i
  unfold encode
  rw [decode_marks hm]
  by_cases hi:i∈M
  · simp [hi,decodeX,prv_nxt]
  · by_cases hp:prv i∈M
    · simp [hi,hp,decodeX,decodeD,nxt_prv]
    · simp [hi,hp,decodeD]
lemma decode_encode_D {n:ℕ} {x d:Fin n→ℕ} (hr:recNat x d) :
    decodeD (marks x d) (encode x d)=d := by
  have hm:=marks_match hr
  funext i
  by_cases hi:i∈marks x d
  · obtain ⟨hpos,hbound⟩:=marks_left_pos hr hi
    simp only [decodeD,hi,ite_true,encode,hm i hi,ite_false,prv_nxt]
    have hxp:0<x (nxt i):=(mem_marks x d i).mp hi |>.2
    omega
  · by_cases hp:prv i∈marks x d
    · have hz:=(mem_marks x d (prv i)).mp hp
      rw [nxt_prv] at hz
      simp [decodeD,hi,hp,hz.1]
    · simp [decodeD,hi,hp,encode]
lemma decode_encode_X {n:ℕ} {x d:Fin n→ℕ} (hr:recNat x d) :
    decodeX (marks x d) (encode x d)=x := by
  have hd:=decode_encode_D hr
  funext i
  unfold decodeX
  rw [hd]
  by_cases hp:prv i∈marks x d
  · have hh:=(mem_marks x d (prv i)).mp hp
    rw [nxt_prv] at hh
    simp [hp,encode,nxt_prv]
    omega
  · by_cases hz:d i=0
    · have hx:¬0<x i:=by
        intro hh
        exact hp (by simpa [mem_marks,nxt_prv,hz] using hh)
      simp [hp,hz,show x i=0 by omega]
    · have hh:=hr i
      simp [hp,hz]
      omega
lemma decode_slot_identity {n:ℕ} {M:Finset (Fin n)} (hm:Match M) (s:Fin n→ℕ) (i:Fin n) :
    decodeD M s i+(if prv i∈M then s i else 0)=s i+(if i∈M then s (nxt i)+1 else 0) := by
  by_cases hi:i∈M
  · simp [decodeD,hi,match_prev hm hi,add_assoc]
  · by_cases hp:prv i∈M <;> simp [decodeD,hi,hp]
lemma decode_sum {n:ℕ} {M:Finset (Fin n)} (hm:Match M) (s:Fin n→ℕ) :
    (∑ i,decodeD M s i)=M.card+∑ i,s i := by
  have hs: (∑ i,decodeD M s i)+(∑ i,if prv i∈M then s i else 0)=
    (∑ i,s i)+(∑ i,if i∈M then s (nxt i)+1 else 0):=by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun i _=>decode_slot_identity hm s i)
  have hshift:(∑ i,if prv i∈M then s i else 0)=(∑ i,if i∈M then s (nxt i) else 0):=by
    simpa only [prv_nxt] using (sum_nxt (fun i=>if prv i∈M then s i else 0)).symm
  have hsplit:(∑ i,if i∈M then s (nxt i)+1 else 0)=
    (∑ i,if i∈M then s (nxt i) else 0)+M.card:=by
    rw [←sum_filter,←sum_filter,sum_add_distrib]
    simp
  rw [hshift,hsplit] at hs
  omega
#print axioms decode_rec
#print axioms encode_decode
#print axioms decode_encode_X
#print axioms decode_encode_D
#print axioms decode_sum
end DK
