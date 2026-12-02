module
public import Common
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace DouaiRankTwo

def rotateQ (q : Fin 4) (a b : ℤ) : Ray :=
  match q.val with
  | 0 => (a,b)
  | 1 => (-b,a)
  | 2 => (-a,-b)
  | _ => (b,-a)

/-- Every nonzero integral ray has a unique half-open quadrant and positive
first/nonnegative second local coordinate. -/
structure Phase where
  q : Fin 4
  a : ℤ
  b : ℤ
  apos : 0<a
  bnonneg : 0≤b

def Phase.ray (p : Phase) : Ray := rotateQ p.q p.a p.b

noncomputable def Phase.frac (p : Phase) : ℝ := (p.b:ℝ)/((p.a:ℝ)+(p.b:ℝ))

noncomputable def Phase.key (p : Phase) : ℝ := p.q.val+p.frac

theorem Phase.frac_bounds (p : Phase) : 0≤p.frac ∧ p.frac<1 := by
  have ha : (0:ℝ)<p.a := by exact_mod_cast p.apos
  have hb : (0:ℝ)≤p.b := by exact_mod_cast p.bnonneg
  have hden : 0<(p.a:ℝ)+(p.b:ℝ) := by linarith
  exact ⟨div_nonneg hb hden.le,(div_lt_iff₀ hden).2 (by linarith)⟩

theorem Phase.key_bounds (p : Phase) : 0≤p.key ∧ p.key<4 := by
  have hq : (p.q.val:ℝ)≤3 := by exact_mod_cast (show p.q.val≤3 by omega)
  have hz : (0:ℝ)≤p.q.val := Nat.cast_nonneg _
  have h := p.frac_bounds
  unfold Phase.key
  constructor <;> linarith

/-- Positive oriented angle less than a half-turn, in perimeter coordinates
of the rational diamond, with wrap-around at 4. -/
def Arc (s t : ℝ) : Prop := (s<t ∧ t<s+2) ∨ t+2<s

theorem phase_det_sign (p r : Phase) :
    0<det p.ray r.ray ↔ Arc p.key r.key := by
  rcases p with ⟨i,a,b,ha,hb⟩
  rcases r with ⟨j,c,d,hc,hd⟩
  let s : ℝ := (b:ℝ)/((a:ℝ)+(b:ℝ))
  let t : ℝ := (d:ℝ)/((c:ℝ)+(d:ℝ))
  have har : (0:ℝ)<a := by exact_mod_cast ha
  have hbr : (0:ℝ)≤b := by exact_mod_cast hb
  have hcr : (0:ℝ)<c := by exact_mod_cast hc
  have hdr : (0:ℝ)≤d := by exact_mod_cast hd
  have hden1 : 0<(a:ℝ)+(b:ℝ) := by linarith
  have hden2 : 0<(c:ℝ)+(d:ℝ) := by linarith
  have hs0 : 0≤s := div_nonneg hbr hden1.le
  have hs1 : s<1 := (div_lt_iff₀ hden1).2 (by linarith)
  have ht0 : 0≤t := div_nonneg hdr hden2.le
  have ht1 : t<1 := (div_lt_iff₀ hden2).2 (by linarith)
  have hst : 0<a*d-b*c ↔ s<t := by
    change (0:ℤ)<a*d-b*c ↔ (b:ℝ)/((a:ℝ)+(b:ℝ)) < (d:ℝ)/((c:ℝ)+(d:ℝ))
    rw [div_lt_div_iff₀ hden1 hden2]
    constructor
    · intro h
      have h' : (0:ℝ)<(a:ℝ)*d-(b:ℝ)*c := by exact_mod_cast h
      linarith
    · intro h
      have h' : (0:ℝ)<(a:ℝ)*d-(b:ℝ)*c := by linarith
      exact_mod_cast h'
  have hts : 0<b*c-a*d ↔ t<s := by
    change (0:ℤ)<b*c-a*d ↔ (d:ℝ)/((c:ℝ)+(d:ℝ)) < (b:ℝ)/((a:ℝ)+(b:ℝ))
    rw [div_lt_div_iff₀ hden2 hden1]
    constructor
    · intro h
      have h' : (0:ℝ)<(b:ℝ)*c-(a:ℝ)*d := by exact_mod_cast h
      linarith
    · intro h
      have h' : (0:ℝ)<(b:ℝ)*c-(a:ℝ)*d := by linarith
      exact_mod_cast h'
  have hp : 0<a*c+b*d := add_pos_of_pos_of_nonneg (mul_pos ha hc) (mul_nonneg hb hd)
  fin_cases i <;> fin_cases j <;>
    norm_num [Phase.ray,Phase.key,Phase.frac,rotateQ,det,Arc] <;>
    change _ ↔ (_ ∨ _) <;>
    rw [show ((b:ℝ)/((a:ℝ)+(b:ℝ)))=s by rfl,show ((d:ℝ)/((c:ℝ)+(d:ℝ)))=t by rfl]
  all_goals
    constructor <;> intro h <;>
    first
    | have hh := hst.mp (by linarith : 0<a*d-b*c)
      left; constructor <;> linarith
    | have hh := hts.mp (by linarith : 0<b*c-a*d)
      right; linarith
    | have hh := hts.mp (by linarith : 0<b*c-a*d)
      left; constructor <;> linarith
    | left; constructor <;> linarith
    | right; linarith
    | have hh : s<t := by rcases h with h|h <;> linarith
      have hh' := hst.mpr hh
      linarith
    | have hh : t<s := by rcases h with h|h <;> linarith
      have hh' := hts.mpr hh
      linarith
    | linarith
    | rcases h with h|h <;> exfalso <;> linarith

#print axioms phase_det_sign
end DouaiRankTwo


