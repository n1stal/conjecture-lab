module
public import Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace SuperStandardIncidence
open Finset
open scoped BigOperators

def bit (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> decide

@[simp] theorem prefix_zero {n} (a : Word n) : prefixCount a 0 = 0 := by
  simp [prefixCount]

theorem prefix_mono {n} (a : Word n) {t r} (h : t ≤ r) :
    prefixCount a t ≤ prefixCount a r := by
  apply card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2.1 h, hi.2.2⟩

theorem prefix_bound {n} (a : Word n) (t : ℕ) :
    prefixCount a t ≤ n := by simp only [prefixCount]; exact (card_le_card (filter_subset _ _)).trans (by simp)

theorem prefix_weight {n} (a : Word n) {t} (ht : t ≤ n) :
    prefixCount a t ≤ weight a := prefix_mono a ht

theorem prefix_cons {n} (b : Bool) (a : Word n) (r : ℕ) :
    prefixCount (Fin.cons b a) (r+1) = bit b + prefixCount a r := by
  unfold prefixCount
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, Nat.zero_lt_succ, true_and, Fin.cons_succ, Fin.val_succ,
    Nat.succ_lt_succ_iff, bit]

theorem prefix_head_tail {n} (a : Word (n+1)) (r : ℕ) :
    prefixCount a (r+1) = bit (a 0) + prefixCount (Fin.tail a) r := by
  conv_lhs => rw [← Fin.cons_self_tail a]
  exact prefix_cons _ _ _

theorem weight_head_tail {n} (a : Word (n+1)) :
    weight a = bit (a 0) + weight (Fin.tail a) := prefix_head_tail a n

theorem weight_cons {n} (b : Bool) (a : Word n) :
    weight (Fin.cons b a) = bit b + weight a := prefix_cons b a n

@[simp] theorem weight_empty (a : Word 0) : weight a = 0 := by
  simp [weight]

theorem prefix_le_len {n} (a : Word n) {r : ℕ} (hr : r ≤ n) : prefixCount a r ≤ r := by
  induction n generalizing r with
  | zero =>
    have he : r=0 := by omega
    subst r
    simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [prefix_head_tail]
      have h := ih (Fin.tail a) (by omega : r ≤ n)
      have hb := bit_le_one (a 0)
      omega

theorem prefix_diff_le {n} (a : Word n) {t r : ℕ} (ht : t ≤ r) (hr : r ≤ n) :
    prefixCount a r - prefixCount a t ≤ r-t := by
  induction n generalizing t r with
  | zero =>
    have he : r=0 := by omega
    subst r
    simp
  | succ n ih =>
    cases t with
    | zero => simpa using prefix_le_len a hr
    | succ t =>
      cases r with
      | zero => omega
      | succ r =>
        rw [prefix_head_tail, prefix_head_tail]
        have h := ih (Fin.tail a) (by omega : t≤r) (by omega : r≤n)
        omega

def Board {n : ℕ} (k t x : ℕ) (b : Word n) : Prop :=
  x + weight b = k ∧ ∀ r ≤ n, 2*(x + prefixCount b r) ≤ t+r

def Safe {n : ℕ} (k t x : ℕ) (a : Word n) : Prop :=
  x + weight a ≤ k ∧ k ≤ x+(n-weight a) ∧
  ∀ r ≤ n, 2*(x + prefixCount a r) ≤ t+r

def GoodMask {n : ℕ} (k t : ℕ) (a : Word n) : Prop :=
  ∀ u ≤ n,
    let aw := weight a - prefixCount a u
    let x := k - (n-u-aw)
    x+aw ≤ k ∧
    ∀ r ≤ n-u, 2*(x+(prefixCount a (u+r)-prefixCount a u)) ≤ t+u+r

theorem board_cons {n} (k t x : ℕ) (b : Bool) (w : Word n) :
    Board k t x (Fin.cons b w) ↔ 2*x≤t ∧ Board k (t+1) (x+bit b) w := by
  unfold Board
  rw [weight_cons]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨by simpa using h 0 (by omega), by omega, ?_⟩
    intro r hr
    have hh := h (r+1) (by omega)
    rw [prefix_cons] at hh
    omega
  · rintro ⟨hx,he,h⟩
    refine ⟨by omega,?_⟩
    intro r hr
    cases r with
    | zero => simpa using hx
    | succ r =>
      rw [prefix_cons]
      have hh := h r (by omega)
      omega

theorem game_congr {n} (a : Word n) {F G : Word n→Prop}
    (h : ∀x,F x↔G x) : GameWin n F a ↔ GameWin n G a := by
  induction n with
  | zero => exact h a
  | succ n ih =>
    simp only [GameWin]
    split
    · rw [ih (Fin.tail a) (fun x => h (Fin.cons false x)),
        ih (Fin.tail a) (fun x => h (Fin.cons true x))]
    · rw [ih (Fin.tail a) (fun x => h (Fin.cons false x)),
        ih (Fin.tail a) (fun x => h (Fin.cons true x))]

theorem game_mono {n} (a : Word n) {F G : Word n→Prop}
    (h : ∀x,F x→G x) : GameWin n F a → GameWin n G a := by
  induction n with
  | zero => exact h a
  | succ n ih =>
    simp only [GameWin]
    split
    · exact fun ⟨h0,h1⟩ => ⟨ih _ (fun x=>h (Fin.cons false x)) h0,
        ih _ (fun x=>h (Fin.cons true x)) h1⟩
    · exact fun h' => h'.elim
        (fun h0=>Or.inl (ih _ (fun x=>h (Fin.cons false x)) h0))
        (fun h1=>Or.inr (ih _ (fun x=>h (Fin.cons true x)) h1))

theorem game_exists {n} (a : Word n) {F : Word n→Prop}
    (h : GameWin n F a) : ∃w,F w := by
  induction n with
  | zero => exact ⟨a,h⟩
  | succ n ih =>
    simp only [GameWin] at h
    split at h
    · obtain ⟨w,hw⟩:=ih _ h.1
      exact ⟨Fin.cons false w,hw⟩
    · rcases h with h|h
      · obtain ⟨w,hw⟩:=ih _ h
        exact ⟨Fin.cons false w,hw⟩
      · obtain ⟨w,hw⟩:=ih _ h
        exact ⟨Fin.cons true w,hw⟩

theorem game_assignment {n} (a u : Word n) {F : Word n→Prop}
    (h : GameWin n F a) : ∃w,F w ∧ ∀i,a i=true→w i=u i := by
  induction n with
  | zero => exact ⟨a,h,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have step (b : Bool) (hb : a 0=true→b=u 0)
        (hh : GameWin n (fun w=>F (Fin.cons b w)) (Fin.tail a)) :
        ∃w,F w ∧ ∀i,a i=true→w i=u i := by
      obtain ⟨w,hw,hu⟩:=ih (Fin.tail a) (Fin.tail u) hh
      refine ⟨Fin.cons b w,hw,?_⟩
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · intro hi
        simpa using hb hi
      · intro hi
        exact hu j hi
    simp only [GameWin] at h
    cases ha : a 0
    · simp [ha] at h
      rcases h with h|h
      · exact step false (by simp [ha]) h
      · exact step true (by simp [ha]) h
    · simp [ha] at h
      cases hu : u 0
      · exact step false (by simp [hu]) h.1
      · exact step true (by simp [hu]) h.2

theorem prefix_assign_ge {n} (a w : Word n) (h : ∀i,a i=true→w i=true) (r:ℕ) :
    prefixCount a r ≤ prefixCount w r := by
  apply card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1,hi.2.1,h i hi.2.2⟩

theorem weight_assign_zero_le {n} (a w : Word n) (h : ∀i,a i=true→w i=false) :
    weight w ≤ n-weight a := by
  have hd : Disjoint (univ.filter fun i : Fin n => a i=true)
      (univ.filter fun i : Fin n => w i=true) := by
    apply disjoint_left.mpr
    intro i hi hw
    simp only [mem_filter,mem_univ,true_and] at hi hw
    rw [h i hi] at hw
    contradiction
  have hc : ((univ.filter fun i : Fin n => a i=true) ∪ (univ.filter fun i : Fin n => w i=true)).card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
  rw [card_union_of_disjoint hd] at hc
  have ha : weight a = (univ.filter fun i : Fin n => a i=true).card := by
    simp [weight,prefixCount,Fin.is_lt]
  have hw : weight w = (univ.filter fun i : Fin n => w i=true).card := by
    simp [weight,prefixCount,Fin.is_lt]
  rw [←ha,←hw,card_univ,Fintype.card_fin] at hc
  omega

theorem game_safe {n} (k t x : ℕ) (a : Word n) (h : GameWin n (Board k t x) a) :
    Safe k t x a := by
  obtain ⟨w1,hw1,hu1⟩:=game_assignment a (fun _=>true) h
  obtain ⟨w0,hw0,hu0⟩:=game_assignment a (fun _=>false) h
  have h1 := prefix_assign_ge a w1 hu1 n
  have h0 := weight_assign_zero_le a w0 hu0
  refine ⟨?_,?_,?_⟩
  · change weight a ≤ weight w1 at h1
    have he := hw1.1
    omega
  · have he := hw0.1
    omega
  · intro r hr
    have he := hw1.2 r hr
    have hh := prefix_assign_ge a w1 hu1 r
    omega

theorem game_suffix {n} (k t x : ℕ) (a : Word n) (h : GameWin n (Board k t x) a) :
    ∀u≤n,2*(weight a-prefixCount a u)≤n-u := by
  induction n generalizing t x with
  | zero =>
    intro u hu
    have he : u=0:=by omega
    subst u
    simp
  | succ n ih =>
    intro u hu
    cases u with
    | zero =>
      simp only [prefix_zero,Nat.sub_zero]
      obtain ⟨h1,h2,_⟩:=game_safe k t x a h
      omega
    | succ u =>
      have hs : ∃b : Bool, GameWin n (Board k (t+1) (x+bit b)) (Fin.tail a) := by
        simp only [GameWin] at h
        have aux (b : Bool) (hh : GameWin n (fun w=>Board k t x (Fin.cons b w)) (Fin.tail a)) :
            GameWin n (Board k (t+1) (x+bit b)) (Fin.tail a) :=
          game_mono _ (fun w hw=>(board_cons k t x b w).mp hw |>.2) hh
        split at h
        · exact ⟨false,aux false h.1⟩
        · rcases h with h|h
          · exact ⟨false,aux false h⟩
          · exact ⟨true,aux true h⟩
      obtain ⟨b,hb⟩:=hs
      have h' := ih (t+1) (x+bit b) (Fin.tail a) hb u (by omega)
      rw [weight_head_tail,prefix_head_tail]
      omega

theorem goodMask_tail {n} (k t : ℕ) (a : Word (n+1))
    (h : GoodMask k t a) : GoodMask k (t+1) (Fin.tail a) := by
  intro u hu
  have hh := h (u+1) (by omega)
  dsimp only at hh ⊢
  rw [weight_head_tail,prefix_head_tail] at hh
  have he : weight (Fin.tail a)-prefixCount (Fin.tail a) u =
      bit (a 0)+weight (Fin.tail a)-(bit (a 0)+prefixCount (Fin.tail a) u) := by omega
  have hn : n+1-(u+1)=n-u := by omega
  rw [←he,hn] at hh
  refine ⟨hh.1,?_⟩
  intro r hr
  have hh' := hh.2 r hr
  have hrs : u+1+r=(u+r)+1 := by omega
  rw [hrs,prefix_head_tail] at hh'
  omega

theorem safe_initial_min {n} (a : Word n) (k t : ℕ) (h : GoodMask k t a) :
    Safe k t (k-(n-weight a)) a := by
  have hh := h 0 (by omega)
  simp only [prefix_zero,Nat.sub_zero,Nat.zero_add] at hh
  refine ⟨hh.1,by omega,hh.2⟩

theorem safe_univ_tail {n} (a : Word (n+1)) (ha : a 0=true) (k t x : ℕ)
    (h : Safe k t x a) (b : Bool) :
    Safe k (t+1) (x+bit b) (Fin.tail a) := by
  obtain ⟨h1,h2,h3⟩:=h
  rw [weight_head_tail,ha,bit_true] at h1 h2
  have hw := prefix_bound (Fin.tail a) n
  change weight (Fin.tail a)≤n at hw
  have hb := bit_le_one b
  refine ⟨by omega,by omega,?_⟩
  intro r hr
  have he:=h3 (r+1) (by omega)
  rw [prefix_head_tail,ha,bit_true] at he
  omega

theorem safe_exist_tail {n} (a : Word (n+1)) (ha : a 0=false) (k t x : ℕ)
    (h : Safe k t x a) (hg : GoodMask k t a) :
    ∃b : Bool, Safe k (t+1) (x+bit b) (Fin.tail a) := by
  obtain ⟨h1,h2,h3⟩:=h
  rw [weight_head_tail,ha,bit_false,Nat.zero_add] at h1 h2
  have hw := prefix_bound (Fin.tail a) n
  change weight (Fin.tail a)≤n at hw
  by_cases h' : k≤x+(n-weight (Fin.tail a))
  · refine ⟨false,?_⟩
    simp only [bit_false,Nat.add_zero,Safe]
    refine ⟨h1,h',?_⟩
    intro r hr
    have he:=h3 (r+1) (by omega)
    rw [prefix_head_tail,ha,bit_false,Nat.zero_add] at he
    omega
  · have he : x+1=k-(n-weight (Fin.tail a)) := by omega
    refine ⟨true,?_⟩
    simpa only [bit_true,he] using safe_initial_min (Fin.tail a) k (t+1) (goodMask_tail k t a hg)

theorem game_from_safe {n} (k t x : ℕ) (a : Word n) (h : Safe k t x a)
    (hg : GoodMask k t a) : GameWin n (Board k t x) a := by
  induction n generalizing t x with
  | zero =>
    change Board k t x a
    unfold Board
    obtain ⟨h1,h2,h3⟩:=h
    simp only [weight_empty,Nat.add_zero,Nat.zero_sub] at h1 h2 ⊢
    exact ⟨by omega,h3⟩
  | succ n ih =>
    have hx : 2*x≤t := by simpa using h.2.2 0 (by omega)
    have aux (b : Bool) (hh : Safe k (t+1) (x+bit b) (Fin.tail a)) :
        GameWin n (fun w=>Board k t x (Fin.cons b w)) (Fin.tail a) :=
      game_mono _ (fun w hw=>(board_cons k t x b w).mpr ⟨hx,hw⟩)
        (ih (t+1) (x+bit b) _ hh (goodMask_tail k t a hg))
    simp only [GameWin]
    cases ha : a 0
    · simp only [Bool.false_eq_true,ite_false]
      obtain ⟨b,hb⟩:=safe_exist_tail a ha k t x h hg
      cases b
      · exact Or.inl (aux false hb)
      · exact Or.inr (aux true hb)
    · simp only [ite_true]
      exact ⟨aux false (safe_univ_tail a ha k t x h false),
        aux true (safe_univ_tail a ha k t x h true)⟩

end SuperStandardIncidence
