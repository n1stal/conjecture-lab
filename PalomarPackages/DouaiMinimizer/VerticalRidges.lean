module
public import TipCoordinates
public import TipIndependence
public import LatticeLength
@[expose] public section
namespace DouaiSharp
open Finset DouaiVariance

theorem vertical_length_dvd {k i n:ℕ}(hi:i<k)(u:ℕ→Fin n→ℤ):
    syl i∣latticeLength (verticalNormal k u) (u i):=by
  apply dvd_gcd_iff.mpr
  intro j _
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  exact vertical_dvd hi u j

theorem vertical_length_bound {k i n:ℕ}{V:Type*}(hi:i<k)(u:ℕ→Fin n→ℤ)
    (x:V→Fin n→ℤ)(hw:∀j<k,∀v,dotZ (u j) (x v)≤1)
    (v:V)(hc:primalSlack u x v i=syl i)(hz:∀j<k,j≠i→primalSlack u x v j=0):
    syl i≤latticeLength (verticalNormal k u) (u i):=by
  have hn:verticalNormal k u≠u i:=by
    intro e
    have h:=tipCoord_slack hi u x hw v
    have h1:=tipCoord_eq_at_corner hi hi u x hw v hc hz
    have h0:tipCoord k u i=0:=by funext j;simp [tipCoord,e]
    rw [h0] at h1
    simp [dotZ] at h1
  exact Nat.le_of_dvd (length_pos hn) (vertical_length_dvd hi u)

theorem vertical_support {k n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)
    (hw:∀i<k,∀v,dotZ (u i) (x v)≤1)
    (shell:∀v,slackNum k (primalSlack u x v)≤den k):
    ∀v,dotZ (verticalNormal k u) (x v)≤1:=by
  intro v
  rw [vertical_slack u x hw v]
  have e:(slackNum k (primalSlack u x v):ℤ)≤den k:=by exact_mod_cast shell v
  omega

theorem vertical_tip_tight {k i n:ℕ}{V:Type*}(hi:i<k)(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)
    (hw:∀j<k,∀v,dotZ (u j) (x v)≤1)
    (v:V)(hc:primalSlack u x v i=syl i)(hz:∀j<k,j≠i→primalSlack u x v j=0):
    dotZ (verticalNormal k u) (x v)=1:=by
  have E:slackNum k (primalSlack u x v)=den k:=by
    unfold slackNum
    rw [sum_eq_single i]
    · rw [hc,coef_mul k i hi]
    · intro j hj hn;rw [hz j (mem_range.mp hj) hn,mul_zero]
    · intro h;exact False.elim (h (mem_range.mpr hi))
  rw [vertical_slack u x hw v,E]
  ring

theorem vertical_tip_family {k n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)
    (hw:∀j<k,∀v,dotZ (u j) (x v)≤1)
    (v:Fin k→V)(p:Fin k)(w:V)(hne:x w≠x (v p))
    (hc:∀i:Fin k,primalSlack u x (v i) i=syl i)
    (hz:∀i:Fin k,∀j<k,j≠i→primalSlack u x (v i) j=0)
    (hcw:primalSlack u x w p=syl p)
    (hzw:∀j<k,j≠p→primalSlack u x w j=0):
    LinearIndependent ℝ (fun i:Fin k⊕Unit=>realVec (x (Sum.elim v (fun _=>w) i))) ∧
    (∀i:Fin k⊕Unit,dotZ (verticalNormal k u) (x (Sum.elim v (fun _=>w) i))=1) ∧
    ∀j:Fin k,j≠p→∀i:Fin k⊕Unit,i≠Sum.inl j→
      dotZ (u j) (x (Sum.elim v (fun _=>w) i))=1:=by
  have ht(i j:Fin k):dotZ (tipCoord k u i) (x (v j))=if i=j then 1 else 0:=by
    have h:=tipCoord_eq_at_corner i.isLt j.isLt u x hw (v j) (hc j) (hz j)
    by_cases e:i=j
    · subst i;simpa using h
    · have en:(i:ℕ)≠j:=fun H=>e (Fin.ext H)
      simpa [e,en] using h
  have htw(i:Fin k):dotZ (tipCoord k u i) (x w)=if i=p then 1 else 0:=by
    have h:=tipCoord_eq_at_corner i.isLt p.isLt u x hw w hcw hzw
    by_cases e:i=p
    · subst i;simpa using h
    · have en:(i:ℕ)≠p:=fun H=>e (Fin.ext H)
      simpa [e,en] using h
  refine ⟨?_,?_,?_⟩
  · have H:=tips_double_linIndependent u (fun i=>x (v i)) p (x w) hne ht htw
    convert H using 1
    funext i
    cases i <;> rfl
  · intro i
    cases i with
    | inl i => exact vertical_tip_tight i.isLt u x hw (v i) (hc i) (hz i)
    | inr i => exact vertical_tip_tight p.isLt u x hw w hcw hzw
  · intro j hj i hne'
    cases i with
    | inl i =>
      have hji:(j:ℕ)≠i:=by
        intro eq;apply hne'; exact congrArg Sum.inl (Fin.ext eq.symm)
      have e:=primalSlack_int u x (v i) j (hw j j.isLt (v i))
      rw [hz i j j.isLt hji,Nat.cast_zero] at e
      change dotZ (u j) (x (v i))=1
      linarith
    | inr i =>
      have hji:(j:ℕ)≠p:=fun eq=>hj (Fin.ext eq)
      have e:=primalSlack_int u x w j (hw j j.isLt w)
      rw [hzw j j.isLt hji,Nat.cast_zero] at e
      change dotZ (u j) (x w)=1
      linarith

#print axioms vertical_tip_family
#print axioms vertical_length_bound
end DouaiSharp
