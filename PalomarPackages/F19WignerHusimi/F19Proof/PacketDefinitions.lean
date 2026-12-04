module
public import F19Proof.ChirpedGaussian
public import F19Proof.ExactCertificate

@[expose] public section
/-! Literal finite Gaussian packet witness and radix separation geometry. -/
namespace F19
noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 600000

def sValue : ℝ := 100
def separation : ℝ := (10:ℝ)^40
def angle (j:Fin 12):ℝ := j.val*Real.pi/12
def G22 (s t:ℝ):ℝ:=s⁻¹^2*Real.sin t^2+s^2*Real.cos t^2
def G12 (s t:ℝ):ℝ:=(s⁻¹^2-s^2)*Real.cos t*Real.sin t

/-- Actual normalized chirped Gaussian parameter for the rotated precision. -/
def zParam (s t:ℝ):ℂ:=⟨(G22 s t)⁻¹,G12 s t/G22 s t⟩

theorem G22_pos (t:ℝ):0 < G22 sValue t := by
  have he:=Real.sin_sq_add_cos_sq t
  unfold G22 sValue
  norm_num
  nlinarith [sq_nonneg (Real.sin t),sq_nonneg (Real.cos t)]

theorem zParam_pos (j:Fin 12):0 < (zParam sValue (angle j)).re :=
  inv_pos.mpr (G22_pos _)

def packet (j:Fin 12):Wave 3:=fun y=>∏ a:Fin 3,chirp (zParam sValue (angle j)) (y a)
def positionShiftAt (R:ℝ) (j:Fin 12):Pos 3:=fun a=>if a=0 then R*3^j.val else 0
def shiftedPacketAt (R:ℝ) (j:Fin 12):Wave 3:=fun y=>packet j (y-positionShiftAt R j)
def psiAt (R:ℝ):Wave 3:=fun y=>∑ j:Fin 12,shiftedPacketAt R j y
def normalizedPsiAt (R:ℝ):Wave 3:=fun y=>(Real.sqrt (normSqWave (psiAt R)):ℂ)⁻¹*psiAt R y
def positionShift := positionShiftAt separation
def shiftedPacket := shiftedPacketAt separation
def psi := psiAt separation
def normalizedPsi := normalizedPsiAt separation

def epsilonBound : ℝ := 88*sValue^13/separation
def tailBound : ℝ := 384*sValue^14/separation^2

theorem epsilon_tail_lt :
    Real.pi/2*epsilonBound+Real.pi*tailBound<1/100000000 :=
  phase_error_small

theorem threePow_mod (n:ℕ) (hn:0<n):(3:ℕ)^n%3=0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  rw [pow_succ,Nat.mul_mod]
  simp

theorem one_add_threePow_mod_ne (n:ℕ):(1+(3:ℕ)^n)%3≠0 := by
  obtain rfl | hn := eq_or_ne n 0
  · decide
  · rw [Nat.add_mod,threePow_mod n (by omega)]
    decide

theorem min_exponent_unique (i j k l:ℕ) (hij:i≤j) (hkl:k≤l)
    (h:(3:ℕ)^i+3^j=3^k+3^l):i=k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hfactor (a:ℕ) (ha:i≤a):(3:ℕ)^a=3^i*3^(a-i):=by
      rw [←pow_add,Nat.add_sub_of_le ha]
    rw [hfactor j hij,hfactor k (by omega),hfactor l (by omega)] at h
    have h' : (3:ℕ)^i*(1+3^(j-i))=3^i*(3^(k-i)+3^(l-i)) := by
      simpa [Nat.mul_add] using h
    have h'':=Nat.mul_left_cancel (by positivity:(0:ℕ)<3^i) h'
    have hm:=congrArg (fun n:ℕ=>n%3) h''
    have hzero : (3^(k-i)+3^(l-i))%3=0 := by
      rw [Nat.add_mod,threePow_mod _ (by omega),threePow_mod _ (by omega)]
    rw [hzero] at hm
    exact one_add_threePow_mod_ne _ hm
  · have hfactor (a:ℕ) (ha:k≤a):(3:ℕ)^a=3^k*3^(a-k):=by
      rw [←pow_add,Nat.add_sub_of_le ha]
    rw [hfactor l hkl,hfactor i (by omega),hfactor j (by omega)] at h
    have h' : (3:ℕ)^k*(1+3^(l-k))=3^k*(3^(i-k)+3^(j-k)) := by
      simpa [Nat.mul_add] using h.symm
    have h'':=Nat.mul_left_cancel (by positivity:(0:ℕ)<3^k) h'
    have hm:=congrArg (fun n:ℕ=>n%3) h''
    have hzero : (3^(i-k)+3^(j-k))%3=0 := by
      rw [Nat.add_mod,threePow_mod _ (by omega),threePow_mod _ (by omega)]
    rw [hzero] at hm
    exact one_add_threePow_mod_ne _ hm

theorem unordered_sum_unique (i j k l:ℕ) (hij:i≤j) (hkl:k≤l)
    (h:(3:ℕ)^i+3^j=3^k+3^l):i=k∧j=l := by
  obtain rfl:=min_exponent_unique i j k l hij hkl h
  refine ⟨rfl,?_⟩
  have hh:(3:ℕ)^j=3^l:=by omega
  exact (pow_right_strictMono₀ (by norm_num : (1:ℕ)<3)).injective hh

end
end F19
