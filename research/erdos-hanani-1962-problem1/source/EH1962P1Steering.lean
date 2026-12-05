module
public import EH1962P1Tolerance
public import EH1962Cesaro

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- The explicit sign prescribed by the running deviation and its
running integral. A zero term remains harmless. -/
def steerSign (a δ d T : ℝ) : ℝ :=
  if T ≤ 0 then
    if δ ≤ d-a then -1 else 1
  else
    if d+a ≤ -δ then 1 else -1

def steeringState (a δ : ℕ → ℝ) (L : ℝ) : ℕ → ℝ×ℝ
  | 0 => (-L,0)
  | n+1 =>
    let s := steeringState a δ L n
    let d' := s.1 + steerSign (a (n+1)) (δ (n+1)) s.1 s.2 * a (n+1)
    (d',s.2+d')

def steerD (a δ : ℕ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  (steeringState a δ L n).1

def steerT (a δ : ℕ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  (steeringState a δ L n).2

def steerSigns (a δ : ℕ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  steerSign (a n) (δ n) (steerD a δ L (n-1)) (steerT a δ L (n-1))

theorem steerSign_disj (a δ d T : ℝ) :
    steerSign a δ d T = -1 ∨ steerSign a δ d T = 1 := by
  unfold steerSign
  split <;> split <;> simp

theorem steerSigns_signed (a δ : ℕ → ℝ) (L : ℝ) : Signed (steerSigns a δ L) := by
  intro n hn
  exact steerSign_disj _ _ _ _

theorem steerD_zero (a δ : ℕ → ℝ) (L : ℝ) : steerD a δ L 0 = -L := rfl
theorem steerT_zero (a δ : ℕ → ℝ) (L : ℝ) : steerT a δ L 0 = 0 := rfl

theorem steerD_succ (a δ : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    steerD a δ L (n+1) = steerD a δ L n + steerSigns a δ L (n+1)*a (n+1) := by
  simp [steerD,steerSigns,steerT,steeringState]

theorem steerT_succ (a δ : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    steerT a δ L (n+1) = steerT a δ L n + steerD a δ L (n+1) := by
  simp [steerT,steerD,steeringState]

theorem steerD_step (a δ : ℕ → ℝ) (L : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    steerD a δ L n = steerD a δ L (n-1) + steerSigns a δ L n*a n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  simpa using steerD_succ a δ L k

theorem steerT_step (a δ : ℕ → ℝ) (L : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    steerT a δ L n = steerT a δ L (n-1)+steerD a δ L n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  simpa using steerT_succ a δ L k

theorem steerD_eq_partial (a δ : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    steerD a δ L n = partialSum a (steerSigns a δ L) n-L := by
  induction n with
  | zero => simp [steerD_zero,partialSum]
  | succ n ih =>
    rw [steerD_succ,ih]
    have h := partial_sub (a:=a) (ε:=steerSigns a δ L) (show n ≤ n+1 by omega)
    rw [Nat.Ioc_succ_singleton,Finset.sum_singleton] at h
    linarith

theorem steerT_eq_prefix (a δ : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    steerT a δ L n = ∑ k ∈ Finset.Icc 1 n, (partialSum a (steerSigns a δ L) k-L) := by
  induction n with
  | zero => simp [steerT_zero]
  | succ n ih =>
    rw [steerT_succ,ih,steerD_eq_partial,Finset.sum_Icc_succ_top (by omega)]

theorem steerT_eq_cesaro (a δ : ℕ → ℝ) (L : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    steerT a δ L n/(n:ℝ) = cesaro a (steerSigns a δ L) n-L := by
  rw [steerT_eq_prefix,Finset.sum_sub_distrib,Finset.sum_const]
  have hc : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  rw [hc,nsmul_eq_mul,cesaro]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn']

/-- Local state estimate for a strict upward step ending nonnegative. -/
theorem steer_up_scalar {a δ d T : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hup : d < d+steerSign a δ d T*a)
    (hpost : 0 ≤ d+steerSign a δ d T*a) :
    T ≤ 0 ∧ 0 < a ∧ d+steerSign a δ d T*a < 2*a+δ := by
  unfold steerSign at hup hpost ⊢
  by_cases hT : T ≤ 0
  · rw [ite_eq_left hT] at hup hpost ⊢
    by_cases hb : δ ≤ d-a
    · rw [ite_eq_left hb] at hup
      linarith
    · rw [ite_eq_right hb] at hup hpost ⊢
      exact ⟨hT,by linarith,by push Not at hb; linarith⟩
  · rw [ite_eq_right hT] at hup hpost ⊢
    by_cases hb : d+a ≤ -δ
    · rw [ite_eq_left hb] at hpost
      linarith
    · rw [ite_eq_right hb] at hup
      linarith

/-- Mirror estimate for a strict downward step ending nonpositive. -/
theorem steer_down_scalar {a δ d T : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hdown : d+steerSign a δ d T*a < d)
    (hpost : d+steerSign a δ d T*a ≤ 0) :
    0 < T ∧ 0 < a ∧ -(d+steerSign a δ d T*a) < 2*a+δ := by
  unfold steerSign at hdown hpost ⊢
  by_cases hT : T ≤ 0
  · rw [ite_eq_left hT] at hdown hpost ⊢
    by_cases hb : δ ≤ d-a
    · rw [ite_eq_left hb] at hpost
      linarith
    · rw [ite_eq_right hb] at hdown
      linarith
  · rw [ite_eq_right hT] at hdown hpost ⊢
    by_cases hb : d+a ≤ -δ
    · rw [ite_eq_left hb] at hdown
      linarith
    · rw [ite_eq_right hb] at hdown hpost ⊢
      exact ⟨by push Not at hT; exact hT,by linarith,by push Not at hb; linarith⟩

theorem steerD_disj {a δ : ℕ → ℝ} {L : ℝ} (n : ℕ) (hn : 1 ≤ n) :
    steerD a δ L n-steerD a δ L (n-1)=a n ∨ 
      steerD a δ L n-steerD a δ L (n-1) = -a n := by
  have h := steerD_step a δ L hn
  rcases steerSigns_signed a δ L n hn with hneg | hpos
  · rw [hneg] at h
    right
    linarith
  · rw [hpos] at h
    left
    linarith

theorem steerD_up {a δ : ℕ → ℝ} {L : ℝ} (n : ℕ) (hn : 1 ≤ n)
    (ha : 0 ≤ a n) (hδ : 0 < δ n)
    (hu : steerD a δ L (n-1) < steerD a δ L n)
    (hp : 0 ≤ steerD a δ L n) :
    steerT a δ L (n-1) ≤ 0 ∧ 0 < a n ∧ steerD a δ L n < 2*a n+δ n := by
  rw [steerD_step a δ L hn] at hu hp ⊢
  exact steer_up_scalar ha hδ hu hp

theorem steerD_down {a δ : ℕ → ℝ} {L : ℝ} (n : ℕ) (hn : 1 ≤ n)
    (ha : 0 ≤ a n) (hδ : 0 < δ n)
    (hu : steerD a δ L n < steerD a δ L (n-1))
    (hp : steerD a δ L n ≤ 0) :
    0 < steerT a δ L (n-1) ∧ 0 < a n ∧ -steerD a δ L n < 2*a n+δ n := by
  rw [steerD_step a δ L hn] at hu hp ⊢
  exact steer_down_scalar ha hδ hu hp

end ErdosHanani1962
