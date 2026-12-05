module
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SSGraphIntersections

/-- Length of the longest common prefix of two finite words. -/
def lcp {α : Type} [DecidableEq α] : List α → List α → ℕ
  | a::as, b::bs => if a=b then 1+lcp as bs else 0
  | _,_ => 0

@[simp] theorem lcp_nil_left {α : Type} [DecidableEq α] (b : List α) :
    lcp [] b=0 := by cases b <;> rfl

@[simp] theorem lcp_nil_right {α : Type} [DecidableEq α] (a : List α) :
    lcp a []=0 := by cases a <;> rfl

theorem lcp_symm {α : Type} [DecidableEq α] (a b : List α) : lcp a b=lcp b a := by
  induction a generalizing b with
  | nil => simp
  | cons a as ih =>
    cases b with
    | nil => simp
    | cons b bs =>
      by_cases h:a=b
      · subst b
        simp [lcp,ih]
      · simp [lcp,h,Ne.symm h]

lemma cons_head_mono {α : Type} [LinearOrder α] {a b : α} {as bs : List α}
    (h:a::as≤b::bs) : a≤b := by
  rcases lt_or_eq_of_le h with h|h
  · exact List.head_le_of_lt h
  · have h' := (List.cons.inj h).1
    simpa [h']

lemma cons_tail_mono {α : Type} [LinearOrder α] {a : α} {as bs : List α}
    (h:a::as≤a::bs) : as≤bs := by
  rcases lt_or_eq_of_le h with h|h
  · exact le_of_lt ((List.lex_cons_iff (r:=(·<·))).mp h)
  · exact le_of_eq (List.cons.inj h).2

/-- In lexicographic order, prefix classes are intervals. This exact
median identity is their quantitative form, and eliminates the need to
materialize an exponential feature space. -/
theorem lcp_between {α : Type} [LinearOrder α] {a b c : List α}
    (hab:a≤b) (hbc:b≤c) : lcp a c=min (lcp a b) (lcp b c) := by
  induction a generalizing b c with
  | nil => simp
  | cons x xs ih =>
    cases c with
    | nil => simp
    | cons z zs =>
      cases b with
      | nil =>
        have hlt : ([]:List α)<x::xs := List.Lex.nil
        exact (not_le_of_gt hlt hab).elim
      | cons y ys =>
        have hxy:=cons_head_mono hab
        have hyz:=cons_head_mono hbc
        by_cases hxz:x=z
        · have hxy' : x=y := le_antisymm hxy (by simpa [hxz] using hyz)
          subst y
          subst z
          have h:=ih (cons_tail_mono hab) (cons_tail_mono hbc)
          simp [lcp]
          omega
        · by_cases hxy':x=y
          · have hyz':y≠z := fun h=>hxz (hxy'.trans h)
            simp [lcp,hxz,hxy',hyz']
          · by_cases hyz':y=z
            · simp [lcp,hxz,hxy',hyz']
            · simp [lcp,hxz,hxy',hyz']

/-- Four positions in either lexicographic orientation. -/
theorem lcp_four {α : Type} [LinearOrder α] {a b c d : List α}
    (h:(a≤b ∧ b≤c ∧ c≤d) ∨ (d≤c ∧ c≤b ∧ b≤a)) :
    lcp a d=min (lcp a c) (lcp b d) ∧
    lcp a c≤lcp b c ∧ lcp b d≤lcp b c := by
  rcases h with ⟨hab,hbc,hcd⟩|⟨hdc,hcb,hba⟩
  · have h1:=lcp_between hab hbc
    have h2:=lcp_between hbc hcd
    have h3:=lcp_between (hab.trans hbc) hcd
    omega
  · have h1:=lcp_between hdc hcb
    have h2:=lcp_between hcb hba
    have h3:=lcp_between (hdc.trans hcb) hba
    rw [lcp_symm d b,lcp_symm d c,lcp_symm c b] at h1
    rw [lcp_symm c a,lcp_symm c b,lcp_symm b a] at h2
    rw [lcp_symm d a,lcp_symm d b,lcp_symm b a] at h3
    omega

/-- Strictly increasing convex quadratic, in a form convenient for both
historical graph-intersection problems. -/
def quad (c t : ℕ) : ℝ := ((t:ℝ)+c)*((t:ℝ)+c+1)

lemma quad_four {c W X Y Z : ℕ}
    (hWX:W≤X) (hWY:W≤Y) (hXZ:X≤Z) (hYZ:Y≤Z) (hSum:X+Y≤W+Z) :
    quad c X+quad c Y≤quad c W+quad c Z := by
  have hwx : (W:ℝ)≤X := by exact_mod_cast hWX
  have hwy : (W:ℝ)≤Y := by exact_mod_cast hWY
  have hxz : (X:ℝ)≤Z := by exact_mod_cast hXZ
  have hyz : (Y:ℝ)≤Z := by exact_mod_cast hYZ
  have hsum : (X:ℝ)+Y≤W+Z := by exact_mod_cast hSum
  let T : ℝ := (W:ℝ)+Z-X
  have hyT : (Y:ℝ)≤T := by dsimp [T];linarith
  have hp : 0≤(T-(Y:ℝ))*(T+Y+2*c+1) := by
    refine mul_nonneg (sub_nonneg.mpr hyT) ?_
    have hy : 0≤(Y:ℝ) := Nat.cast_nonneg _
    have hc : 0≤(c:ℝ) := Nat.cast_nonneg _
    linarith
  have hq : 0≤((X:ℝ)-W)*(Z-X) :=
    mul_nonneg (sub_nonneg.mpr hwx) (sub_nonneg.mpr hxz)
  dsimp [T] at hp
  unfold quad
  nlinarith only [hp,hq]

/-- The off-diagonal quadrangle inequality for two simultaneous word
orders. It is exactly the interval-indicator proof in scalar form. -/
theorem two_lcp_quad {α : Type} [LinearOrder α] (c : ℕ)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : List α}
    (h₁:(a₁≤b₁ ∧ b₁≤c₁ ∧ c₁≤d₁) ∨ (d₁≤c₁ ∧ c₁≤b₁ ∧ b₁≤a₁))
    (h₂:(a₂≤b₂ ∧ b₂≤c₂ ∧ c₂≤d₂) ∨ (d₂≤c₂ ∧ c₂≤b₂ ∧ b₂≤a₂)) :
    quad c (lcp a₁ c₁+lcp a₂ c₂)+quad c (lcp b₁ d₁+lcp b₂ d₂)≤
    quad c (lcp a₁ d₁+lcp a₂ d₂)+quad c (lcp b₁ c₁+lcp b₂ c₂) := by
  obtain ⟨h₁w,h₁x,h₁y⟩:=lcp_four h₁
  obtain ⟨h₂w,h₂x,h₂y⟩:=lcp_four h₂
  apply quad_four
  · omega
  · omega
  · omega
  · omega
  · omega

end SSGraphIntersections
