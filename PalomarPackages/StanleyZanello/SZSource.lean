module
public import SZFinal
@[expose] public section
open Finset
namespace SZ

lemma part_zero_index (n:ℕ) : part n 0=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [part_small (by omega) (by omega)]
    simpa using ih

lemma part_one_index (n:ℕ) : part n 1=0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [part_small (by omega) (by omega)]
    simpa using ih

lemma part_two_index (n:ℕ) (hn:1≤n) : part n 2=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz:n=0
    · subst n; decide
    rw [part_small (by omega) (by omega)]
    simpa using ih (by omega)

lemma shift_one_failure (k A B:ℕ) (hk:5≤k) (hA:2≤A)
    (hcenter:2+(k-2)*B=k*A) :
    firstDiff k A 1-firstDiff (k-2) B 0=-1 ∧
    firstDiff k A 2-firstDiff (k-2) B 1=1 := by
  have hB:1≤B:=by
    by_contra! hh
    have hz:B=0:=by omega
    rw [hz,mul_zero,add_zero] at hcenter
    have hmul:10≤k*A:=by
      calc
        _ = 5*2:=rfl
        _ ≤ k*A:=Nat.mul_le_mul hk hA
    omega
  rw [firstDiff_early k A 1 (by omega),firstDiff_early (k-2) B 0 (by omega),
      firstDiff_early k A 2 (by omega),firstDiff_early (k-2) B 1 (by omega)]
  norm_num [partZ,part_zero_index,part_one_index,part_two_index (k-1) (by omega)]

/-- Original shift in Stanley–Zanello's notation. The parity hypothesis makes
the integer division exact, including when b exceeds m. -/
def sourceShift (k m b:ℕ) : ℤ := ((k:ℤ)*((m:ℤ)-(b:ℤ)))/2+(b:ℤ)-2*(k:ℤ)+2

lemma source_shift_eq (k m b:ℕ) (hp:Even ((k:ℤ)*((m:ℤ)-(b:ℤ)))) :
    2*sourceShift k m b = (k:ℤ)*(m:ℤ)-4*(k:ℤ)+4-((k:ℤ)-2)*(b:ℤ) := by
  unfold sourceShift
  obtain ⟨q,hq⟩:=hp
  have he:2*((k:ℤ)*((m:ℤ)-(b:ℤ))/2)=(k:ℤ)*((m:ℤ)-(b:ℤ)):=by omega
  linarith [show (k:ℤ)*((m:ℤ)-(b:ℤ))=(k:ℤ)*(m:ℤ)-(k:ℤ)*(b:ℤ) by ring]

/-- All quantifiers and the exception in Conjecture 1.1(iv), as stated in
arXiv:1711.10033v2. The upper bound on b is written without division. -/
theorem stanley_zanello_original (k:ℕ) (hk:5≤k) :
    ∃ m0:ℕ, k+2≤m0 ∧ ∀ m b:ℕ, m0≤m →
      k-2≤b → ((k:ℤ)-2)*(b:ℤ)≤(k:ℤ)*(m:ℤ)-4*(k:ℤ)+4 →
      Even ((k:ℤ)*((m:ℤ)-(b:ℤ))) →
      ((∀ r:ℕ, 2*r≤k*(m-k) →
        firstDiff (k-2) (b-(k-2)) ((r:ℤ)-sourceShift k m b) ≤firstDiff k (m-k) r) ↔
      ((k:ℤ)-2)*(b:ℤ)≠(k:ℤ)*(m:ℤ)-4*(k:ℤ)+2) := by
  obtain ⟨A0,hA0⟩:=stanley_zanello k hk
  refine ⟨A0+k+2,by omega,?_⟩
  intro m b hm hb hbnd hp
  let A:=m-k
  let B:=b-(k-2)
  let s:=sourceShift k m b
  have hshift:=source_shift_eq k m b hp
  have hs:0≤s:=by dsimp [s]; linarith
  have hsN:((s.toNat:ℕ):ℤ)=s:=Int.toNat_of_nonneg hs
  have hA:A0≤A:=by dsimp [A]; omega
  have hA2:2≤A:=by dsimp [A]; omega
  have hcenter:2*s.toNat+(k-2)*B=k*A:=by
    have hcastA:(A:ℤ)=(m:ℤ)-k:=by dsimp [A]; rw [Nat.cast_sub (show k≤m by omega)]
    have hcastB:(B:ℤ)=(b:ℤ)-((k:ℤ)-2):=by
      dsimp [B]
      rw [Nat.cast_sub hb,Nat.cast_sub (by omega:2≤k)]
      norm_num
    have hcastK:((k-2:ℕ):ℤ)=(k:ℤ)-2:=by rw [Nat.cast_sub (by omega:2≤k)]; norm_num
    exact_mod_cast (show (2:ℤ)*(s.toNat:ℤ)+((k-2:ℕ):ℤ)*(B:ℤ)=(k:ℤ)*(A:ℤ) by
      rw [hsN,hcastA,hcastB,hcastK]
      dsimp [s] at *
      linarith [show ((k:ℤ)-2)*((b:ℤ)-((k:ℤ)-2))=
        ((k:ℤ)-2)*(b:ℤ)-((k:ℤ)-2)^2 by ring,
        show (k:ℤ)*((m:ℤ)-(k:ℤ))=(k:ℤ)*(m:ℤ)-(k:ℤ)^2 by ring])
  have hExc : s.toNat≠1 ↔ ((k:ℤ)-2)*(b:ℤ)≠(k:ℤ)*(m:ℤ)-4*(k:ℤ)+2 := by
    have he : s.toNat=1 ↔ ((k:ℤ)-2)*(b:ℤ)=(k:ℤ)*(m:ℤ)-4*(k:ℤ)+2 := by
      constructor
      · intro h; rw [h] at hsN; dsimp [s] at hsN; linarith
      · intro h; have hh:s=1:=by dsimp [s]; linarith
        omega
    exact not_congr he
  constructor
  · intro halls
    apply hExc.mp
    intro h1
    have hs1:s=1:=by omega
    have hcent1:2+(k-2)*B=k*A:=by simpa [h1] using hcenter
    have hbad:=(shift_one_failure k A B hk hA2 hcent1).1
    have hmid:2*1≤k*A:=by
      calc
        _ ≤ 1*A:=by omega
        _ ≤ k*A:=Nat.mul_le_mul_right _ (by omega)
    have hh:=halls 1 hmid
    change firstDiff (k-2) B (1-s)≤firstDiff k A 1 at hh
    rw [hs1,sub_self] at hh
    omega
  · intro hex r hr
    have hh:=hA0 A B s.toNat hA hcenter (hExc.mpr hex) r hr
    rw [hsN] at hh
    exact hh
#print axioms stanley_zanello_original
end SZ
