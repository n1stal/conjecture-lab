module
public import MizziCycle
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
@[expose] public section
namespace Mizzi

structure OrbitModel (V I : Type*) where
  m : I → ℕ
  m_pos : ∀ i, 0 < m i
  point : I → ℤ → V
  eq_iff : ∀ i j x y, point i x = point j y ↔ i=j ∧ (m i:ℤ) ∣ (x-y)
  cover : ∀ v, ∃ i x, point i x = v

def CycleAt {V : Type*} (A : V → V → Prop) {k : ℕ} (hk : 0<k) (f : Fin k → V) : Prop :=
  Function.Injective f ∧ ∀ i, A (f i) (f (next hk i))

def HasCycle {V : Type*} (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ hk : 0<k, ∃ f : Fin k → V, CycleAt A hk f

def HasTwo {V : Type*} (A : V → V → Prop) (k : ℕ) : Prop :=
  ∃ hk : 0<k, ∃ f g : Fin k → V, CycleAt A hk f ∧ CycleAt A hk g ∧ ∀ i j, f i ≠ g j

namespace OrbitModel
variable {V I : Type*} (M : OrbitModel V I)
variable (R : I → I → ℤ → Prop)

def adj (b : ℤ) (u v : V) : Prop :=
  ∃ i j x y, M.point i x = u ∧ M.point j y = v ∧ R i j (x+y+b)

-- All subsequent cycle constructions use these exact edge rules from the orbit model.
def Fits (A : V → V → Prop) (b : ℤ) : Prop :=
  ∀ i j x y, A (M.point i x) (M.point j y) ↔ R i j (x+y+b)

theorem not_dvd_small (i : I) {t : ℤ} (ht : 0<t) (hmt : t < (M.m i:ℤ)) :
    ¬ (M.m i:ℤ) ∣ t := by
  intro h
  exact (not_le_of_gt hmt) (Int.le_of_dvd ht h)

theorem lift_injective {k : ℕ} (f : Fin k → I) (hf : Function.Injective f) (x : ℕ → ℤ) :
    Function.Injective (fun i : Fin k => M.point (f i) (x i.val)) := by
  intro i j e
  exact hf ((M.eq_iff ..).mp e).1

theorem lift_cycle {A : V → V → Prop} {b : ℤ}
    (hfit : M.Fits R A b) {k : ℕ} (hk : 0<k) (f : Fin k → I)
    (hf : Function.Injective f) (x : ℕ → ℤ)
    (h : ∀ i, R (f i) (f (next hk i)) (x i.val + x (next hk i).val + b)) :
    CycleAt A hk (fun i => M.point (f i) (x i.val)) := by
  refine ⟨M.lift_injective f hf x, ?_⟩
  intro i
  exact (hfit ..).2 (h i)

theorem lift_two {A : V → V → Prop} {b : ℤ}
    (hfit : M.Fits R A b) {k : ℕ} (hk : k%2=1) (f : Fin k → I)
    (hf : Function.Injective f) (x : ℕ → ℤ)
    (h : ∀ i, R (f i) (f (next (by omega : 0<k) i))
      (x i.val + x (next (by omega : 0<k) i).val + b))
    (t : ℤ) (ht : 0<t) (htm : ∀ i, t < (M.m (f i):ℤ))
    (hclose : ∀ i j z, (M.m j:ℤ) ∣ (2*t) → R i j z → R i j (z+2*t))
    (hperiod : (M.m (f ⟨0,by omega⟩):ℤ) ∣ (2*t)) :
    HasTwo A k := by
  have hk0 : 0<k := by omega
  let y := fun i => x i + alt i * t
  have hy (i : Fin k) :
      R (f i) (f (next hk0 i)) (y i.val + y (next hk0 i).val + b) := by
    by_cases hi : i.val+1 = k
    · have hz : next hk0 i = ⟨0,hk0⟩ := by
        apply Fin.ext
        simp [next,hi]
      have ha : alt i.val = 1 := by
        unfold alt
        have : i.val % 2 = 0 := by omega
        simp [this]
      have hh := h i
      rw [hz] at hh ⊢
      have hh' := hclose _ _ _ hperiod hh
      dsimp [y]
      rw [ha,alt_zero]
      convert hh' using 1 <;> ring
    · have hil : i.val+1<k := by omega
      have hz : (next hk0 i).val = i.val+1 := Nat.mod_eq_of_lt hil
      have hh := h i
      dsimp [y]
      rw [hz,alt_succ,neg_mul]
      rw [hz] at hh
      convert hh using 1 <;> ring
  refine ⟨hk0,_,_,M.lift_cycle R hfit hk0 f hf x h,
    M.lift_cycle R hfit hk0 f hf y hy,?_⟩
  intro i j e
  have h' := (M.eq_iff ..).mp e
  have hij := hf h'.1
  subst j
  dsimp [y] at h'
  have hd := h'.2
  have hd' : (M.m (f i):ℤ) ∣ t := by
    unfold alt at hd
    split_ifs at hd with hh
    · have hq : x i.val - (x i.val + 1*t) = -t := by ring
      rw [hq, Int.dvd_neg] at hd
      exact hd
    · have hq : x i.val - (x i.val + -1*t) = t := by ring
      rwa [hq] at hd
  exact M.not_dvd_small (f i) ht (htm i) hd'

def modIndex {k : ℕ} (hk : 0<k) (i : Fin (2*k)) : Fin k :=
  ⟨i.val % k, Nat.mod_lt _ hk⟩

theorem next_modIndex {k : ℕ} (hk : 0<k) (i : Fin (2*k)) :
    modIndex hk (next (by omega : 0<2*k) i) = next hk (modIndex hk i) := by
  apply Fin.ext
  simp only [modIndex,next]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2)]
  exact (Nat.mod_add_mod _ _ _).symm

theorem modIndex_two {k : ℕ} (hk : 0<k) (i j : Fin (2*k))
    (h : modIndex hk i = modIndex hk j) :
    i.val=j.val ∨ i.val=j.val+k ∨ j.val=i.val+k := by
  have him := Nat.mod_add_div i.val k
  have hjm := Nat.mod_add_div j.val k
  have hmod : i.val%k=j.val%k := congrArg Fin.val h
  have hi : i.val / k < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hj : j.val / k < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hi' : i.val/k=0 ∨ i.val/k=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hi)
  have hj' : j.val/k=0 ∨ j.val/k=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hj)
  rcases hi' with hi'|hi' <;> rcases hj' with hj'|hj' <;> simp [hi',hj'] at him hjm <;> omega

theorem next_parity {k : ℕ} (hk : 0<k) (i : Fin (2*k)) :
    (next (by omega : 0<2*k) i).val % 2 = 1 - i.val%2 := by
  by_cases h : i.val+1=2*k
  · simp [next,h]
    omega
  · have hl : i.val+1<2*k := by omega
    simp [next,Nat.mod_eq_of_lt hl]
    omega

theorem lift_double {A : V → V → Prop} {b c : ℤ}
    (hfit : M.Fits R A c) {k : ℕ} (hk : k%2=1) (f : Fin k → I)
    (hf : Function.Injective f) (x : ℕ → ℤ)
    (h : ∀ i, R (f i) (f (next (by omega : 0<k) i))
      (x i.val + x (next (by omega : 0<k) i).val + b))
    (p q : ℤ) (hpq : p+q+c=b)
    (hdist : ∀ i, ¬ (M.m (f i):ℤ) ∣ (p-q)) :
    HasCycle A (2*k) := by
  have hk0 : 0<k := by omega
  let v := fun i : Fin (2*k) =>
    M.point (f (modIndex hk0 i)) (x (modIndex hk0 i).val + if i.val%2=0 then p else q)
  refine ⟨by omega,v,?_,?_⟩
  · intro i j e
    have h' := (M.eq_iff ..).mp e
    have he := hf h'.1
    rcases modIndex_two hk0 i j he with h0|h1|h2
    · exact Fin.ext h0
    · have hp : i.val%2 ≠ j.val%2 := by omega
      have hd := h'.2
      rw [he] at hd
      by_cases hi : i.val%2=0
      · have hj : j.val%2≠0 := by omega
        simp [hi,hj] at hd
        exact (hdist (modIndex hk0 j) hd).elim
      · have hj : j.val%2=0 := by omega
        simp [hi,hj] at hd
        have heq : q-p = -(p-q) := by ring
        rw [heq,Int.dvd_neg] at hd
        exact (hdist (modIndex hk0 j) hd).elim
    · have hp : i.val%2 ≠ j.val%2 := by omega
      have hd := h'.2
      rw [he] at hd
      by_cases hi : i.val%2=0
      · have hj : j.val%2≠0 := by omega
        simp [hi,hj] at hd
        exact (hdist (modIndex hk0 j) hd).elim
      · have hj : j.val%2=0 := by omega
        simp [hi,hj] at hd
        have heq : q-p = -(p-q) := by ring
        rw [heq,Int.dvd_neg] at hd
        exact (hdist (modIndex hk0 j) hd).elim
  · intro i
    dsimp [v]
    apply (hfit ..).2
    rw [next_modIndex]
    have hh := h (modIndex hk0 i)
    have hp := next_parity hk0 i
    by_cases hi : i.val%2=0
    · simp [hi] at hp
      have hn : (next (by omega : 0<2*k) i).val%2≠0 := by omega
      simp [hi,hn]
      convert hh using 1 <;> omega
    · have hi' : i.val%2=1 := by omega
      have hn : (next (by omega : 0<2*k) i).val%2=0 := by omega
      simp [hi,hn]
      convert hh using 1 <;> omega
end OrbitModel
end Mizzi
