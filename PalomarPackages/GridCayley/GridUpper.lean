module

public import GridCyclic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
set_option linter.unusedSimpArgs false
namespace GridCayley
open Finset
def upperSize (r:ℕ) := r*(r+2)
def upperMap (r:ℕ) (p:Point) : ZMod (upperSize r) :=
 (p.1+((r:ℤ)+1)*p.2:ℤ)
def upperSet (r:ℕ) : Finset (ZMod (upperSize r)) :=
 {1,-1,(((r:ℤ)+1:ℤ):ZMod (upperSize r)),-(((r:ℤ)+1:ℤ):ZMod (upperSize r))}

theorem upperDiff {r:ℕ} (p q:Point) :
 upperMap r q-upperMap r p=((q.1-p.1)+((r:ℤ)+1)*(q.2-p.2):ℤ) := by
 unfold upperMap
 push_cast
 ring

theorem small_mod_eq {n:ℕ} {a b:ℤ} (hlo:-(n:ℤ)<a-b) (hhi:a-b<(n:ℤ))
 (he:(a:ZMod n)=(b:ZMod n)) : a=b := by
 have h := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp he
 have h' : (n:ℤ)∣a-b := by simpa [dvd_neg] using (dvd_neg.mpr h)
 obtain ⟨k,hk⟩ := h'
 by_cases hp:0<k
 · have hn:0<(n:ℤ) := by omega
   have hkk : (n:ℤ)*1≤(n:ℤ)*k := mul_le_mul_of_nonneg_left (by omega) (by omega)
   omega
 · by_cases hzero:k=0
   · simp [hzero] at hk; omega
   · have hkk : (n:ℤ)*k≤(n:ℤ)*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
     simp at hkk
     omega

theorem small_diff_range {r:ℕ} {u v:ℤ} (hu:-(r:ℤ)<u) (hu':u<(r:ℤ))
 (hv:-(r:ℤ)<v) (hv':v<(r:ℤ)) :
 -((upperSize r:ℤ)-((r:ℤ)+2))≤u+((r:ℤ)+1)*v ∧
 u+((r:ℤ)+1)*v≤(upperSize r:ℤ)-((r:ℤ)+2) := by
 have hL : ((r:ℤ)+1)*(-(r:ℤ)+1)≤((r:ℤ)+1)*v :=
   mul_le_mul_of_nonneg_left (by omega) (by omega)
 have hU : ((r:ℤ)+1)*v≤((r:ℤ)+1)*((r:ℤ)-1) :=
   mul_le_mul_of_nonneg_left (by omega) (by omega)
 unfold upperSize
 push_cast
 constructor <;> nlinarith

theorem small_coord_eq {r:ℕ} (_hr:3≤r) {u v c:ℤ}
 (hu:-(r:ℤ)<u) (hu':u<(r:ℤ))
 (hv:-(r:ℤ)<v) (hv':v<(r:ℤ))
 (hc:-((r:ℤ)+1)≤c ∧ c≤(r:ℤ)+1)
 (he:((u+((r:ℤ)+1)*v:ℤ):ZMod (upperSize r))=(c:ZMod (upperSize r))) :
 u+((r:ℤ)+1)*v=c := by
 obtain ⟨hL,hU⟩ := small_diff_range hu hu' hv hv'
 apply small_mod_eq (n:=upperSize r) (b:=c) (by omega) (by omega) he

theorem upper_coord_zero {r:ℕ} (hr:3≤r) {u v:ℤ}
 (hu:-(r:ℤ)≤u) (hu':u≤(r:ℤ))
 (he:u+((r:ℤ)+1)*v=0) : u=0 ∧ v=0 := by
 by_cases hv:0<v
 · have h : ((r:ℤ)+1)*1≤((r:ℤ)+1)*v := mul_le_mul_of_nonneg_left (by omega) (by omega)
   omega
 · by_cases hv0:v=0
   · simp [hv0] at he; omega
   · have h : ((r:ℤ)+1)*v≤((r:ℤ)+1)*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
     simp at h
     omega

theorem upper_coord_adj {r:ℕ} (hr:3≤r) {u v:ℤ}
 (hu:-(r:ℤ)<u) (hu':u<(r:ℤ))
 (he:u+((r:ℤ)+1)*v=1 ∨ u+((r:ℤ)+1)*v=-1 ∨
   u+((r:ℤ)+1)*v=(r:ℤ)+1 ∨ u+((r:ℤ)+1)*v=-((r:ℤ)+1)) :
 (u=1 ∧ v=0) ∨ (u=-1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v=-1) := by
 rcases he with he|he|he|he
 · left
   have h := upper_coord_zero hr (u:=u-1) (v:=v) (by omega) (by omega) (by omega)
   omega
 · right; left
   have h := upper_coord_zero hr (u:=u+1) (v:=v) (by omega) (by omega) (by omega)
   omega
 · right; right; left
   have h := upper_coord_zero hr (u:=u) (v:=v-1) (by omega) (by omega) (by rw [mul_sub,mul_one]; omega)
   omega
 · right; right; right
   have h := upper_coord_zero hr (u:=u) (v:=v+1) (by omega) (by omega) (by rw [mul_add,mul_one]; omega)
   omega

theorem upper_embedding (r:ℕ) (hr:3≤r) :
 Embeds r (upperSet r) (upperMap r) := by
 constructor
 · intro p hp q hq he
   change p∈grid r at hp
   change q∈grid r at hq
   rw [mem_grid] at hp hq
   have H : upperMap r q-upperMap r p=0 := by rw [he,sub_self]
   rw [upperDiff] at H
   have h := small_coord_eq hr (u:=q.1-p.1) (v:=q.2-p.2) (c:=0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa using H)
   have hh := upper_coord_zero hr (u:=q.1-p.1) (v:=q.2-p.2) (by omega) (by omega) h
   exact Prod.ext (by omega) (by omega)
 · intro p hp q hq
   rw [mem_grid] at hp hq
   rw [upperDiff]
   simp only [upperSet,mem_insert,mem_singleton,Int.cast_add,Int.cast_one,Int.cast_neg]
   constructor
   · intro h
     have U : -((r:ℤ))<q.1-p.1 := by omega
     have U' : q.1-p.1<(r:ℤ) := by omega
     have V : -((r:ℤ))<q.2-p.2 := by omega
     have V' : q.2-p.2<(r:ℤ) := by omega
     have he : (q.1-p.1)+((r:ℤ)+1)*(q.2-p.2)=1 ∨
       (q.1-p.1)+((r:ℤ)+1)*(q.2-p.2)=-1 ∨
       (q.1-p.1)+((r:ℤ)+1)*(q.2-p.2)=(r:ℤ)+1 ∨
       (q.1-p.1)+((r:ℤ)+1)*(q.2-p.2)=-((r:ℤ)+1) := by
       rcases h with h|h|h|h
       · left; exact small_coord_eq hr U U' V V' (c:=1) (by omega) (by simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_neg] using h)
       · right; left; exact small_coord_eq hr U U' V V' (c:=-1) (by omega) (by simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_neg] using h)
       · right; right; left; exact small_coord_eq hr U U' V V' (c:=(r:ℤ)+1) (by omega) (by simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_neg] using h)
       · right; right; right; exact small_coord_eq hr U U' V V' (c:=-((r:ℤ)+1)) (by omega) (by simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_neg] using h)
     have hh := upper_coord_adj hr U U' he
     unfold Adj
     omega
   · intro h
     unfold Adj at h
     rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;>
       simp [h1,h2]
 · intro s hs
   simp only [upperSet,mem_insert,mem_singleton] at hs ⊢
   rcases hs with rfl|rfl|rfl|rfl <;> simp
 · intro h
   simp only [upperSet,mem_insert,mem_singleton] at h
   have hsize : ((r:ℤ)+1)<(upperSize r:ℤ) := by
     unfold upperSize; push_cast
     nlinarith
   rcases h with h|h|h|h
   · have H := small_mod_eq (n:=upperSize r) (a:=0) (b:=1) (by omega) (by omega) (by simpa using h); omega
   · have H := small_mod_eq (n:=upperSize r) (a:=0) (b:=-1) (by omega) (by omega) (by simpa using h); omega
   · have H := small_mod_eq (n:=upperSize r) (a:=0) (b:=(r:ℤ)+1) (by omega) (by omega) (by simpa using h); omega
   · have H := small_mod_eq (n:=upperSize r) (a:=0) (b:=-((r:ℤ)+1)) (by omega) (by omega) (by simpa using h); omega

end GridCayley
