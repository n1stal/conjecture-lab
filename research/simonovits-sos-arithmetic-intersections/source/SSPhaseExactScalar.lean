module
public import SSPhaseExactClip

@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- Sixteen times the exact count for the two filled arm rectangles in
the regime u+v>T, before balancing the unit extrema. All arithmetic is
signed integer arithmetic. -/
def phaseExactRaw16 (T u v c d e h:ℕ) : ℤ :=
  let M:ℤ:=(u:ℤ)+(v:ℤ)-(T:ℤ)
  16*((2*(u:ℤ)+c)*(2*(v:ℤ)+d)+((T:ℤ)+1-u)*((T:ℤ)+1-v)
      -2*M*(M+1)+2*M*((e:ℤ)+h)-(e:ℤ)*h)

/-- Optimized over the balance of u,v at fixed sum z. -/
def phaseExactScore16 (T z c d e h:ℕ) : ℤ :=
  let M:ℤ:=(z:ℤ)-(T:ℤ)
  20*((z:ℤ)^2-((z%2:ℕ):ℤ))+
    16*(((c:ℤ)+d)*z+|(c:ℤ)-d| *((z%2:ℕ):ℤ)+(c:ℤ)*d+
      ((T:ℤ)+1)^2-((T:ℤ)+1)*z-2*M*(M+1)+2*M*((e:ℤ)+h)-(e:ℤ)*h)

lemma phaseExact_score_difference (T u v c d e h:ℕ) :
    phaseExactScore16 T (u+v) c d e h-phaseExactRaw16 T u v c d e h=
      20*(((u:ℤ)-(v:ℤ))^2-(((u+v)%2:ℕ):ℤ))+
      16*(((c:ℤ)-(d:ℤ))*((u:ℤ)-(v:ℤ))+|(c:ℤ)-(d:ℤ)| *(((u+v)%2:ℕ):ℤ)) := by
  unfold phaseExactScore16 phaseExactRaw16
  push_cast
  ring

lemma phaseExact_balance_upper (T u v c d e h:ℕ) (hc:c≤2) (hd:d≤2) :
    phaseExactRaw16 T u v c d e h≤phaseExactScore16 T (u+v) c d e h := by
  have hp : ((u+v)%2)≤1 := by omega
  have hδ : |(c:ℤ)-(d:ℤ)|≤2 := by
    apply abs_le.mpr
    exact ⟨by omega,by omega⟩
  apply sub_nonneg.mp
  rw [phaseExact_score_difference]
  by_cases huv:u=v
  · subst v
    have hm : (u+u)%2=0 := by omega
    simp [hm]
  · by_cases h1:u=v+1
    · have hm : (u+v)%2=1 := by omega
      have hdiff : (u:ℤ)-(v:ℤ)=1 := by omega
      rw [hm,hdiff]
      push_cast
      have hh := neg_abs_le ((c:ℤ)-(d:ℤ))
      nlinarith only [hh]
    · by_cases h2:v=u+1
      · have hm : (u+v)%2=1 := by omega
        have hdiff : (u:ℤ)-(v:ℤ)= -1 := by omega
        rw [hm,hdiff]
        push_cast
        have hh := le_abs_self ((c:ℤ)-(d:ℤ))
        nlinarith only [hh]
      · let A:ℤ:=|(u:ℤ)-(v:ℤ)|
        let B:ℤ:=|(c:ℤ)-(d:ℤ)|
        let p:ℤ:=(((u+v)%2:ℕ):ℤ)
        have hp0 : 0≤p := by dsimp [p];omega
        have hp1 : p≤1 := by dsimp [p];omega
        have hA:2≤A := by
          dsimp [A]
          rcases lt_or_gt_of_ne huv with hl|hr
          · rw [abs_of_nonpos (by omega)]
            omega
          · rw [abs_of_nonneg (by omega)]
            omega
        have hB : B≤2 := hδ
        have hB0 : 0≤B := abs_nonneg _
        have hprod : ((c:ℤ)-(d:ℤ))*((u:ℤ)-(v:ℤ))≥ -B*A := by
          have hh:=neg_abs_le (((c:ℤ)-(d:ℤ))*((u:ℤ)-(v:ℤ)))
          rw [abs_mul] at hh
          simpa only [A,B,neg_mul] using hh
        have hsq:((u:ℤ)-(v:ℤ))^2=A^2 := by simp [A,sq_abs]
        have hmul : B*(A-p)≤2*(A-p) :=
          mul_le_mul_of_nonneg_right hB (by omega)
        have hquad:=mul_nonneg (show 0≤A by omega) (show 0≤A-2 by omega)
        change 0≤20*(((u:ℤ)-(v:ℤ))^2-p)+
          16*(((c:ℤ)-(d:ℤ))*((u:ℤ)-(v:ℤ))+B*p)
        rw [hsq]
        nlinarith only [hprod,hmul,hquad,hA,hp0]

def phaseExactBalU (z c d:ℕ) : ℕ := if c≤d then (z+1)/2 else z/2

def phaseExactBalV (z c d:ℕ) : ℕ := z-phaseExactBalU z c d

lemma phaseExact_balance_sum (z c d:ℕ) :
    phaseExactBalU z c d+phaseExactBalV z c d=z := by
  unfold phaseExactBalV phaseExactBalU
  split_ifs <;> omega

lemma phaseExact_balance_bounds (z c d:ℕ) :
    z/2≤phaseExactBalU z c d ∧ phaseExactBalU z c d≤(z+1)/2 ∧
      z/2≤phaseExactBalV z c d ∧ phaseExactBalV z c d≤(z+1)/2 := by
  unfold phaseExactBalV phaseExactBalU
  split_ifs <;> omega

lemma phaseExact_balance_attained (T z c d e h:ℕ) :
    phaseExactRaw16 T (phaseExactBalU z c d) (phaseExactBalV z c d) c d e h=
      phaseExactScore16 T z c d e h := by
  let u:=phaseExactBalU z c d
  let v:=phaseExactBalV z c d
  have hz:u+v=z := phaseExact_balance_sum z c d
  have hdiff:=phaseExact_score_difference T u v c d e h
  rw [hz] at hdiff
  have hp : (z%2)=0 ∨ (z%2)=1 := by omega
  have htest : ((u:ℤ)-(v:ℤ))=
      (if c≤d then ((z%2:ℕ):ℤ) else -((z%2:ℕ):ℤ)) := by
    dsimp [u,v,phaseExactBalV,phaseExactBalU]
    split_ifs <;> omega
  rw [htest] at hdiff
  rcases hp with hp|hp <;> rw [hp] at hdiff <;> split_ifs at hdiff with hcd
  · change phaseExactRaw16 T u v c d e h=phaseExactScore16 T z c d e h
    have he : phaseExactScore16 T z c d e h-phaseExactRaw16 T u v c d e h=0 := by
      simpa using hdiff
    exact (sub_eq_zero.mp he).symm
  · change phaseExactRaw16 T u v c d e h=phaseExactScore16 T z c d e h
    have he : phaseExactScore16 T z c d e h-phaseExactRaw16 T u v c d e h=0 := by
      simpa using hdiff
    exact (sub_eq_zero.mp he).symm
  · rw [abs_of_nonpos (by omega : (c:ℤ)-(d:ℤ)≤0)] at hdiff
    push_cast at hdiff
    have he : phaseExactScore16 T z c d e h-phaseExactRaw16 T u v c d e h=0 := by
      nlinarith only [hdiff]
    exact (sub_eq_zero.mp he).symm
  · rw [abs_of_nonneg (by omega : 0≤(c:ℤ)-(d:ℤ))] at hdiff
    push_cast at hdiff
    have he : phaseExactScore16 T z c d e h-phaseExactRaw16 T u v c d e h=0 := by
      nlinarith only [hdiff]
    exact (sub_eq_zero.mp he).symm

/-- Strict growth towards the last allowed sum of unit inward arms. -/
lemma phaseExact_score_step (T z c d e h:ℕ) (hroom:z+4≤2*T) :
    phaseExactScore16 T z c d e h<phaseExactScore16 T (z+1) c d e h := by
  let p:ℤ:=((z%2:ℕ):ℤ)
  let q:ℤ:=(((z+1)%2:ℕ):ℤ)
  let A:ℤ:=|(c:ℤ)-(d:ℤ)|
  have hp0:0≤p := by dsimp [p];omega
  have hp1:p≤1 := by dsimp [p];omega
  have hq0:0≤q := by dsimp [q];omega
  have hq1:q≤1 := by dsimp [q];omega
  have hA0:0≤A:=abs_nonneg _
  have hA : A≤(c:ℤ)+(d:ℤ) := by
    dsimp [A]
    apply abs_le.mpr
    constructor <;> omega
  have hmul : 0≤A*(q-p+1) := mul_nonneg hA0 (by omega)
  have heq : phaseExactScore16 T (z+1) c d e h-phaseExactScore16 T z c d e h=
      20*(2*(z:ℤ)+1+p-q)+16*((c:ℤ)+d+A*(q-p)-((T:ℤ)+1)-
        4*((z:ℤ)-(T:ℤ)+1)+2*((e:ℤ)+h)) := by
    unfold phaseExactScore16
    dsimp [p,q,A]
    push_cast
    ring
  apply sub_pos.mp
  rw [heq]
  have hh : (z:ℤ)+4≤2*(T:ℤ) := by exact_mod_cast hroom
  have he : 0≤(e:ℤ)+(h:ℤ) := by positivity
  nlinarith only [hp0,hq1,hA,hmul,hh,he]

lemma phaseExact_score_mono_to (T z w c d e h:ℕ) (hle:z≤w) (hroom:w+4≤2*T) :
    phaseExactScore16 T z c d e h≤phaseExactScore16 T w c d e h := by
  induction w with
  | zero =>
    have hz:z=0 := by omega
    subst z
    rfl
  | succ w ih =>
    by_cases hz:z=w+1
    · subst z
      rfl
    · have hh:=ih (by omega) (by omega)
      exact hh.trans (phaseExact_score_step T w c d e h (by omega)).le

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_balance_upper
#print axioms SimonovitsSos.phaseExact_balance_attained
#print axioms SimonovitsSos.phaseExact_score_mono_to
