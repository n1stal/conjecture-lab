module
public import ActualShell
@[expose] public section
namespace DouaiSharp
open Finset DouaiVariance

def verticalNormal {n:ℕ}(k:ℕ)(u:ℕ→Fin n→ℤ):Fin n→ℤ:=
  fun j=> -(∑i∈range k,(coef k i:ℤ)*u i j)

def tipCoord {n:ℕ}(k:ℕ)(u:ℕ→Fin n→ℤ)(i:ℕ):Fin n→ℤ:=
  fun j=>(verticalNormal k u j-u i j)/(syl i:ℤ)

theorem vertical_dvd {k i n:ℕ}(hi:i<k)(u:ℕ→Fin n→ℤ)(j:Fin n):
    (syl i:ℤ)∣verticalNormal k u j-u i j:=by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  simp only [verticalNormal,Int.cast_sub,Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [sum_eq_single i]
  · rw [coef_zmod_neg_one hi]
    ring
  · intro l hl hne
    rw [show (coef k l:ZMod (syl i))=0 from (ZMod.natCast_eq_zero_iff _ _).mpr
      (coef_cross hi (mem_range.mp hl) hne.symm),zero_mul]
  · intro h;exact False.elim (h (mem_range.mpr hi))

theorem tipCoord_mul {k i n:ℕ}(hi:i<k)(u:ℕ→Fin n→ℤ)(j:Fin n):
    (syl i:ℤ)*tipCoord k u i j=verticalNormal k u j-u i j:=by
  rw [tipCoord,mul_comm,Int.ediv_mul_cancel (vertical_dvd hi u j)]

theorem dotZ_vertical {k n:ℕ}(u:ℕ→Fin n→ℤ)(v:Fin n→ℤ):
    dotZ (verticalNormal k u) v= -(∑i∈range k,(coef k i:ℤ)*dotZ (u i) v):=by
  unfold dotZ
  dsimp [verticalNormal]
  calc
    _ = -(∑j:Fin n, (∑i∈range k,(coef k i:ℤ)*u i j)*v j):=by
      rw [←sum_neg_distrib]
      apply sum_congr rfl;intro j hj;ring
    _ = -(∑i∈range k,(coef k i:ℤ)*∑j:Fin n,u i j*v j):=by
      congr 1
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      rw [mul_sum]
      apply sum_congr rfl;intro j hj;ring

theorem vertical_slack {k n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)
    (hw:∀i<k,∀v,dotZ (u i) (x v)≤1)(v:V):
    dotZ (verticalNormal k u) (x v)=
      (slackNum k (primalSlack u x v):ℤ)-(den k:ℤ)+1:=by
  rw [dotZ_vertical]
  have H:(slackNum k (primalSlack u x v):ℤ)=
      ∑i∈range k,(coef k i:ℤ)*(1-dotZ (u i) (x v)):=by
    unfold slackNum
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [primalSlack_int u x v i (hw i (mem_range.mp hi) v)]
  have e:(∑i∈range k,(coef k i:ℤ))=(den k:ℤ)-1:=by
    rw [←Nat.cast_sum,coef_sumNat,Nat.cast_sub (by have:=den_pos k;omega)]
    simp
  rw [H]
  simp only [mul_sub,mul_one,sum_sub_distrib,e]
  ring

theorem tipCoord_slack {k i n:ℕ}{V:Type*}(hi:i<k)(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)
    (hw:∀i<k,∀v,dotZ (u i) (x v)≤1)(v:V):
    (syl i:ℤ)*dotZ (tipCoord k u i) (x v)=
      (primalSlack u x v i:ℤ)-((den k:ℤ)-(slackNum k (primalSlack u x v):ℤ)):=by
  have h:(syl i:ℤ)*dotZ (tipCoord k u i) (x v)=
      dotZ (verticalNormal k u) (x v)-dotZ (u i) (x v):=by
    unfold dotZ
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [←mul_assoc,tipCoord_mul hi u j]
    ring
  rw [h,vertical_slack u x hw v,primalSlack_int u x v i (hw i hi v)]
  ring

theorem tipCoord_eq_at_corner {k i l n:ℕ}{V:Type*}(hi:i<k)(hl:l<k)
    (u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(hw:∀j<k,∀v,dotZ (u j) (x v)≤1)(v:V)
    (hc:primalSlack u x v l=syl l)(hz:∀j<k,j≠l→primalSlack u x v j=0):
    dotZ (tipCoord k u i) (x v)=if i=l then 1 else 0:=by
  have H:slackNum k (primalSlack u x v)=den k:=by
    unfold slackNum
    rw [sum_eq_single l]
    · rw [hc,coef_mul k l hl]
    · intro j hj hn;rw [hz j (mem_range.mp hj) hn,mul_zero]
    · intro h;exact False.elim (h (mem_range.mpr hl))
  have E:=tipCoord_slack hi u x hw v
  rw [H,sub_self,sub_zero] at E
  have pos:(0:ℤ)<syl i:=by exact_mod_cast syl_pos i
  by_cases e:i=l
  · subst i
    rw [hc] at E
    simp
    nlinarith only [E,pos]
  · rw [hz i hi e,Nat.cast_zero] at E
    simp [e]
    exact (mul_eq_zero.mp E).resolve_left pos.ne'

theorem tipCoord_noncorner {k i n:ℕ}{V:Type*}(hi:i<k)(u:ℕ→Fin n→ℤ)
    (x:V→Fin n→ℤ)(hw:∀j<k,∀v,dotZ (u j) (x v)≤1)(v:V)
    (hn:slackNum k (primalSlack u x v)<den k):
    dotZ (tipCoord k u i) (x v)≤0:=by
  have E:=tipCoord_slack hi u x hw v
  have R:=slack_coord_le_residual hi _ hn
  have R':(primalSlack u x v i:ℤ)≤(den k:ℤ)-(slackNum k (primalSlack u x v):ℤ):=by
    rw [←Nat.cast_sub hn.le]
    exact_mod_cast R
  have pos:(0:ℤ)<syl i:=by exact_mod_cast syl_pos i
  by_contra! h
  nlinarith only [E,R',mul_pos pos h]

def correctedTail {k n:ℕ}(u:ℕ→Fin n→ℤ)(q:ℕ→ℕ)(a:ℕ):Fin n→ℤ:=
  fun j=>u a j+∑i∈range k,(q i:ℤ)*tipCoord k u i j

theorem dotZ_correctedTail {k n:ℕ}(u:ℕ→Fin n→ℤ)(q:ℕ→ℕ)(a:ℕ)(v:Fin n→ℤ):
    dotZ (correctedTail (k:=k) u q a) v=dotZ (u a) v+
      ∑i∈range k,(q i:ℤ)*dotZ (tipCoord k u i) v:=by
  unfold dotZ correctedTail
  simp only [add_mul,sum_add_distrib]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [mul_sum]
  apply sum_congr rfl;intro j hj;ring

theorem correction_support {k n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)
    (hw:∀j<k,∀v,dotZ (u j) (x v)≤1)(a:ℕ)
    (ha:∀v,dotZ (u a) (x v)≤1)(q:ℕ→ℕ)
    (shell:∀v,slackNum k (primalSlack u x v)≤den k)
    (hcorners:∀i<k,∀v,primalSlack u x v i=syl i→
      (∀j<k,j≠i→primalSlack u x v j=0)→q i≤primalSlack u x v a):
    (∀v,dotZ (correctedTail (k:=k) u q a) (x v)≤1) ∧
    (∀i<k,∀v,primalSlack u x v i=syl i→
      (∀j<k,j≠i→primalSlack u x v j=0)→q i=primalSlack u x v a→
      dotZ (correctedTail (k:=k) u q a) (x v)=1):=by
  have aux(i:ℕ)(hi:i<k)(v:V)(hc:primalSlack u x v i=syl i)
      (hz:∀j<k,j≠i→primalSlack u x v j=0):
      dotZ (correctedTail (k:=k) u q a) (x v)=dotZ (u a) (x v)+(q i:ℤ):=by
    rw [dotZ_correctedTail]
    congr 1
    rw [sum_eq_single i]
    · rw [tipCoord_eq_at_corner hi hi u x hw v hc hz];simp
    · intro l hl hn
      rw [tipCoord_eq_at_corner (mem_range.mp hl) hi u x hw v hc hz,ite_eq_right hn,mul_zero]
    · intro h;exact False.elim (h (mem_range.mpr hi))
  refine ⟨?_,?_⟩
  · intro v
    by_cases h:slackNum k (primalSlack u x v)=den k
    · obtain ⟨i,hi,hc,hz⟩:=slack_boundary_corner _ h
      rw [aux i hi v hc hz]
      have he: (q i:ℤ)≤(primalSlack u x v a:ℤ):=by exact_mod_cast hcorners i hi v hc hz
      rw [primalSlack_int u x v a (ha v)] at he
      linarith
    · rw [dotZ_correctedTail]
      have hh:slackNum k (primalSlack u x v)<den k:=lt_of_le_of_ne (shell v) h
      have su:(∑i∈range k,(q i:ℤ)*dotZ (tipCoord k u i) (x v))≤0:=by
        apply sum_nonpos
        intro i hi
        exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (tipCoord_noncorner (mem_range.mp hi) u x hw v hh)
      linarith [ha v]
  · intro i hi v hc hz eq
    rw [aux i hi v hc hz,eq,primalSlack_int u x v a (ha v)]
    ring

#print axioms tipCoord_eq_at_corner
#print axioms correction_support
end DouaiSharp
