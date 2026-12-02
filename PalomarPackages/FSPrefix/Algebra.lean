module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
open Finset
namespace FSPrefix
abbrev PS := PowerSeries ℚ
abbrev QPoly := Polynomial ℚ
open scoped PowerSeries

noncomputable def P (a : ℕ) : QPoly :=
  ∑ k ∈ range a, Polynomial.C (a.choose (k+1):ℚ)*Polynomial.X^k

theorem P_const (a:ℕ) (ha:0<a) : (P a).coeff 0=a := by
  unfold P
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (0:ℚ)) _ = _
  rw [map_sum]
  rw [sum_eq_single 0]
  · simp
  · intro k hk hn
    simp [zero_pow hn]
  · intro h; exact (h (mem_range.mpr ha)).elim

def lengthAt (i:ℕ) : ℕ := 2^(i+1)

noncomputable def p (i:ℕ) : PS := (P (lengthAt i):PS)

theorem p_const (i:ℕ) : PowerSeries.constantCoeff (p i)=(lengthAt i:ℚ) := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,p,Polynomial.coeff_coe,P_const]
  exact pow_pos (by decide) _

theorem p_const_ne (i:ℕ) : PowerSeries.constantCoeff (p i)≠0 := by
  rw [p_const]; unfold lengthAt; positivity

noncomputable def LD (i:ℕ) : PS := ((P (lengthAt i)).derivative:PS) * (p i)⁻¹

noncomputable def Vpoly {L:ℕ} (m:Fin L→ℕ) : QPoly := ∏ i,P (lengthAt i.val)^(m i)

noncomputable def V {L:ℕ} (m:Fin L→ℕ) : PS := (Vpoly m:PS)

noncomputable def logSum {L:ℕ} (m:Fin L→ℕ) : PS :=
  ∑ i,PowerSeries.C (m i:ℚ)*LD i.val

noncomputable def invSum {L:ℕ} (m:Fin L→ℕ) : PS :=
  ∑ i,PowerSeries.C (m i:ℚ)*(p i.val)⁻¹

noncomputable def Cpoly (s:ℕ) : QPoly :=
  ∑ k ∈ range s, if k=0 then 0 else Polynomial.C (s.choose (k+1):ℚ)*Polynomial.X^k

noncomputable def FaceSeries {L:ℕ} (m:Fin L→ℕ) : PS :=
  V m*((Cpoly (∑ i,m i):QPoly)+invSum m)

def Jet (c:ℕ) (f g:PS) : Prop :=
  ∀ j<c,PowerSeries.coeff j f=PowerSeries.coeff j g

theorem jet_add {c:ℕ} {f g h k:PS} (h1:Jet c f g) (h2:Jet c h k) :
    Jet c (f+h) (g+k) := by
  intro j hj
  rw [map_add,map_add,h1 j hj,h2 j hj]

theorem jet_mul {c:ℕ} {f g h k:PS} (h1:Jet c f g) (h2:Jet c h k) :
    Jet c (f*h) (g*k) := by
  intro j hj
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply sum_congr rfl
  intro v hv
  have he:=mem_antidiagonal.mp hv
  rw [h1 v.1 (by omega),h2 v.2 (by omega)]

theorem derivative_power (i n:ℕ) :
    (((P (lengthAt i))^n).derivative:PS)= (p i^n)*(PowerSeries.C (n:ℚ)*LD i) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_pow]
    unfold LD
    have hc := MvPowerSeries.mul_inv_cancel (p i) (by rw [←PowerSeries.constantCoeff_eq]; exact p_const_ne i)
    push_cast
    change PowerSeries.C ((n:ℚ)+1)*(p i)^n*((P (lengthAt i)).derivative:PS) = _
    rw [pow_succ]
    calc
      _ = PowerSeries.C ((n:ℚ)+1)*(p i)^n*((P (lengthAt i)).derivative:PS)*(p i*(p i)⁻¹) := by rw [hc,mul_one]
      _ = _ := by ring

theorem coe_prod_p {L:ℕ} (m:Fin L→ℕ) (S:Finset (Fin L)) :
    ((show QPoly from ∏ i∈S,P (lengthAt i.val)^(m i)):PS)= ∏ i∈S,p i.val^(m i) := by
  change (Polynomial.coeToPowerSeries.ringHom (R:=ℚ)) _ = _
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_pow]
  rfl

theorem derivative_prod_aux {L:ℕ} (m:Fin L→ℕ) (S:Finset (Fin L)) :
    ((∏ i∈S,P (lengthAt i.val)^(m i)).derivative:PS) =
    (∏ i∈S,p i.val^(m i))*(∑ i∈S,PowerSeries.C (m i:ℚ)*LD i.val) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,Polynomial.derivative_mul]
    push_cast
    rw [derivative_power,ih,coe_prod_p]
    simp only [p]
    ring

theorem V_coe {L:ℕ} (m:Fin L→ℕ) :
    V m=∏ i,p i.val^(m i) := coe_prod_p m univ

theorem derivative_V {L:ℕ} (m:Fin L→ℕ) :
    ((Vpoly m).derivative:PS)=V m*logSum m := by
  rw [V_coe]; exact derivative_prod_aux m univ

theorem V_const {L:ℕ} (m:Fin L→ℕ) :
    PowerSeries.constantCoeff (V m)=(2:ℚ)^(∑ i,(i.val+1)*m i) := by
  rw [V_coe,map_prod]
  simp only [map_pow,p_const,lengthAt,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]

theorem jet_of_diff {c:ℕ} {f g:QPoly} {l r:PS}
    (h0:PowerSeries.constantCoeff (f:PS)=PowerSeries.constantCoeff (g:PS))
    (hf:(f.derivative:PS)=(f:PS)*l) (hg:(g.derivative:PS)=(g:PS)*r)
    (h:Jet c l r) : Jet c (f:PS) (g:PS) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    | succ n =>
      have H : PowerSeries.coeff n ((f:PS)*l)=PowerSeries.coeff n ((g:PS)*r) := by
        rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
        apply sum_congr rfl
        intro v hv
        have he:=mem_antidiagonal.mp hv
        rw [ih v.1 (by omega) (by omega),h v.2 (by omega)]
      rw [←hf,←hg,Polynomial.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_derivative,Polynomial.coeff_derivative] at H
      rw [Polynomial.coeff_coe,Polynomial.coeff_coe]
      exact mul_right_cancel₀ (by positivity : (n+1:ℚ)≠0) H

theorem face_jet {L c:ℕ} (m n:Fin L→ℕ)
    (hs:(∑ i,m i)=(∑ i,n i))
    (hp:(∑ i,(i.val+1)*m i)=(∑ i,(i.val+1)*n i))
    (hl:Jet c (logSum m) (logSum n))
    (hi:Jet c (invSum m) (invSum n)) :
    Jet c (FaceSeries m) (FaceSeries n) := by
  have hv:Jet c (V m) (V n) := jet_of_diff (f:=Vpoly m) (g:=Vpoly n) (by change PowerSeries.constantCoeff (V m)=PowerSeries.constantCoeff (V n); rw [V_const,V_const,hp])
    (derivative_V _) (derivative_V _) hl
  unfold FaceSeries
  rw [hs]
  apply jet_mul hv
  exact jet_add (fun _ _=>rfl) hi
end FSPrefix
